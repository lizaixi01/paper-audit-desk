import Audit.A4508
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6196

open Audit.A4508
open scoped Classical

private noncomputable def x0 : Fin 2 → ℝ := fun _ => (1 / 2 : ℝ)

private lemma catalan1_indep_iff (I : Finset (Fin 2)) :
    (catalanMatroidStd 1).indep I ↔ I.card ≤ 1 := by
  change (∀ x : Fin 2,
    (I.filter (fun y => x ≤ y)).card ≤
      ((Finset.univ.filter (fun i : Fin 2 => i.1 % 2 = 1)).filter (fun y => x ≤ y)).card) ↔
    I.card ≤ 1
  have hS : ∀ x : Fin 2,
      ((Finset.univ.filter (fun i : Fin 2 => i.1 % 2 = 1)).filter (fun y => x ≤ y)).card = 1 := by
    decide
  constructor
  · intro h
    have h0 := h 0
    rw [hS 0] at h0
    have hfilt : I.filter (fun y : Fin 2 => (0 : Fin 2) ≤ y) = I := by
      ext y
      simp
    rwa [hfilt] at h0
  · intro h x
    rw [hS x]
    exact le_trans (Finset.card_filter_le _ _) h

private lemma catalan1_isBasis_iff (B : Finset (Fin 2)) :
    isBasis (catalanMatroidStd 1) B ↔ B = {0} ∨ B = {1} := by
  unfold isBasis
  rw [catalan1_indep_iff]
  constructor
  · rintro ⟨hcard, hmax⟩
    have hne : B ≠ ∅ := by
      intro hB
      subst hB
      have h0 : (catalanMatroidStd 1).indep ({0} : Finset (Fin 2)) := by
        rw [catalan1_indep_iff]
        simp
      have heq := hmax {0} h0 (Finset.empty_subset _)
      simp at heq
    have hpos : 0 < B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have h1 : B.card = 1 := by omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨by simp, ?_⟩
      intro I hI hsub
      rw [catalan1_indep_iff] at hI
      exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hI)).symm
    · refine ⟨by simp, ?_⟩
      intro I hI hsub
      rw [catalan1_indep_iff] at hI
      exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hI)).symm

private lemma catalan1_rank : matroidRank (catalanMatroidStd 1) = 1 := by
  unfold matroidRank matroidRankFun basesFinset
  apply le_antisymm
  · apply Finset.sup_le
    intro B hB
    rw [Finset.mem_filter] at hB
    have hB' := (catalan1_isBasis_iff B).mp hB.2
    rcases hB' with rfl | rfl <;> simp
  · have hmem : ({0} : Finset (Fin 2)) ∈ Finset.univ.filter (fun B => isBasis (catalanMatroidStd 1) B) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (catalan1_isBasis_iff {0}).mpr (Or.inl rfl)⟩
    have hle := Finset.le_sup (f := fun B : Finset (Fin 2) => (Finset.univ ∩ B).card) hmem
    simpa using hle

private lemma x0_mem_catalan1_polytope : x0 ∈ matroidPolytope (catalanMatroidStd 1) := by
  unfold matroidPolytope
  have h0 : basisVec ({0} : Finset (Fin 2)) ∈
      convexHull ℝ {x : Fin 2 → ℝ | ∃ B : Finset (Fin 2), isBasis (catalanMatroidStd 1) B ∧ x = basisVec B} := by
    apply subset_convexHull ℝ
    exact ⟨{0}, (catalan1_isBasis_iff {0}).mpr (Or.inl rfl), rfl⟩
  have h1 : basisVec ({1} : Finset (Fin 2)) ∈
      convexHull ℝ {x : Fin 2 → ℝ | ∃ B : Finset (Fin 2), isBasis (catalanMatroidStd 1) B ∧ x = basisVec B} := by
    apply subset_convexHull ℝ
    exact ⟨{1}, (catalan1_isBasis_iff {1}).mpr (Or.inr rfl), rfl⟩
  have hcomb := (convex_convexHull ℝ _) h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have heq : (1 / 2 : ℝ) • basisVec ({0} : Finset (Fin 2)) +
      (1 / 2 : ℝ) • basisVec ({1} : Finset (Fin 2)) = x0 := by
    ext i
    fin_cases i <;> simp [x0, basisVec]
  rwa [heq] at hcomb

private lemma sym_catalan1_x0 : symMatroidIndicator (catalanMatroidStd 1) x0 = 1 := by
  unfold symMatroidIndicator matroidIndicator setIndicator
  have hterm : ∀ σ : Equiv.Perm (Fin 2),
      (if x0 ∘ σ ∈ matroidPolytope (catalanMatroidStd 1) then (1 : ℝ) else 0) = 1 := by
    intro σ
    have hcomp : x0 ∘ σ = x0 := rfl
    simp [hcomp]
    exact x0_mem_catalan1_polytope
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

private lemma rank1_basis_eq (M : FinMatroid 2) (hM : matroidRank M = 1) (B : Finset (Fin 2))
    (hB : isBasis M B) : B = {0} ∨ B = {1} := by
  have hBmem : B ∈ basesFinset M := by
    rw [basesFinset, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hB⟩
  have hle : B.card ≤ 1 := by
    have hsup := Finset.le_sup (f := fun C : Finset (Fin 2) => (Finset.univ ∩ C).card) hBmem
    change (Finset.univ ∩ B).card ≤ matroidRank M at hsup
    rw [hM, Finset.univ_inter] at hsup
    exact hsup
  have hne : B ≠ ∅ := by
    intro hB0
    subst hB0
    have hex : ∃ C ∈ basesFinset M, 0 < C.card := by
      by_contra hno
      have hzero : matroidRank M ≤ 0 := by
        unfold matroidRank matroidRankFun
        apply Finset.sup_le
        intro C hC
        have hC0 : C.card = 0 := by
          by_contra hpos
          exact hno ⟨C, hC, Nat.pos_of_ne_zero hpos⟩
        simp [hC0]
      omega
    obtain ⟨C, hCmem, hCpos⟩ := hex
    rw [basesFinset, Finset.mem_filter] at hCmem
    have hCeq := hB.2 C hCmem.2.1 (Finset.empty_subset _)
    subst hCeq
    simp at hCpos
  have hpos : 0 < B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have h1 : B.card = 1 := by omega
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma sym_eq_or_x0_zero (M : FinMatroid 2) (hM : matroidRank M = 1) :
    symMatroidIndicator M = symMatroidIndicator (catalanMatroidStd 1) ∨
      symMatroidIndicator M x0 = 0 := by
  by_cases hboth : isBasis M {0} ∧ isBasis M {1}
  · left
    have hiff : ∀ B : Finset (Fin 2), isBasis M B ↔ isBasis (catalanMatroidStd 1) B := by
      intro B
      rw [catalan1_isBasis_iff]
      constructor
      · exact rank1_basis_eq M hM B
      · rintro (rfl | rfl)
        · exact hboth.1
        · exact hboth.2
    have hpoly : matroidPolytope M = matroidPolytope (catalanMatroidStd 1) := by
      unfold matroidPolytope
      simp_rw [hiff]
    unfold symMatroidIndicator matroidIndicator
    rw [hpoly]
  · right
    have hx0_not : x0 ∉ matroidPolytope M := by
      by_cases h0 : isBasis M {0}
      · have h1 : ¬ isBasis M {1} := fun h1 => hboth ⟨h0, h1⟩
        have hsub : {x : Fin 2 → ℝ | ∃ B : Finset (Fin 2), isBasis M B ∧ x = basisVec B} ⊆
            {basisVec ({0} : Finset (Fin 2))} := by
          rintro x ⟨B, hB, rfl⟩
          rcases rank1_basis_eq M hM B hB with rfl | rfl
          · rfl
          · exact False.elim (h1 hB)
        intro hx
        have hx' : x0 ∈ convexHull ℝ ({basisVec ({0} : Finset (Fin 2))} : Set (Fin 2 → ℝ)) :=
          convexHull_mono hsub hx
        rw [convexHull_singleton, Set.mem_singleton_iff] at hx'
        have hval := congrArg (fun f => f 0) hx'
        simp [x0, basisVec] at hval
      · have hsub : {x : Fin 2 → ℝ | ∃ B : Finset (Fin 2), isBasis M B ∧ x = basisVec B} ⊆
            {basisVec ({1} : Finset (Fin 2))} := by
          rintro x ⟨B, hB, rfl⟩
          rcases rank1_basis_eq M hM B hB with rfl | rfl
          · exact False.elim (h0 hB)
          · rfl
        intro hx
        have hx' : x0 ∈ convexHull ℝ ({basisVec ({1} : Finset (Fin 2))} : Set (Fin 2 → ℝ)) :=
          convexHull_mono hsub hx
        rw [convexHull_singleton, Set.mem_singleton_iff] at hx'
        have hval := congrArg (fun f => f 0) hx'
        simp [x0, basisVec] at hval
    unfold symMatroidIndicator matroidIndicator setIndicator
    have hterm : ∀ σ : Equiv.Perm (Fin 2),
        (if x0 ∘ σ ∈ matroidPolytope M then (1 : ℝ) else 0) = 0 := by
      intro σ
      have hcomp : x0 ∘ σ = x0 := rfl
      simp [hcomp, hx0_not]
    simp_rw [hterm]
    simp

theorem solution : ¬ Audit.A4508.claim_1 := by
  intro hclaim
  have h1 := (hclaim 1 le_rfl).1
  apply h1
  set f1 : (Fin 2 → ℝ) → ℝ := symMatroidIndicator (catalanMatroidStd 1)
  set C : Set ((Fin 2 → ℝ) → ℝ) := {u | u x0 ≤ 1 ∧ (u x0 = 1 → u = f1)}
  have hC_convex : Convex ℝ C := by
    intro u hu v hv a b ha hb hab
    refine ⟨?_, ?_⟩
    · change a * u x0 + b * v x0 ≤ 1
      nlinarith [hu.1, hv.1]
    · intro hval
      change a * u x0 + b * v x0 = 1 at hval
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1
        have hv1 : v x0 = 1 := by linarith
        have hveq : v = f1 := hv.2 hv1
        simp [hveq]
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          subst ha1
          have hu1 : u x0 = 1 := by linarith
          have hueq : u = f1 := hu.2 hu1
          simp [hueq]
        · have hu1 : u x0 = 1 := by nlinarith [hu.1, hv.1]
          have hv1 : v x0 = 1 := by nlinarith [hu.1, hv.1]
          rw [hu.2 hu1, hv.2 hv1, ← add_smul, hab, one_smul]
  have hsubC : unlabeledMatroidPolytope 1 2 ⊆ C := by
    unfold unlabeledMatroidPolytope
    apply convexHull_min _ hC_convex
    rintro g ⟨M, hM, rfl⟩
    rcases sym_eq_or_x0_zero M hM with heq | hzero
    · refine ⟨?_, fun _ => heq⟩
      rw [heq]
      exact le_of_eq sym_catalan1_x0
    · refine ⟨by linarith, fun hEq => ?_⟩
      linarith
  have hf1_mem : f1 ∈ unlabeledMatroidPolytope 1 2 := by
    unfold unlabeledMatroidPolytope
    apply subset_convexHull ℝ
    exact ⟨catalanMatroidStd 1, catalan1_rank, rfl⟩
  refine ⟨hf1_mem, ?_⟩
  intro u hu v hv hseg
  rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
  have huC := hsubC hu
  have hvC := hsubC hv
  have hval : a * u x0 + b * v x0 = 1 := by
    have h0 := congrArg (fun g => g x0) hcomb
    simpa [f1, sym_catalan1_x0] using h0
  have hu1 : u x0 = 1 := by nlinarith [huC.1, hvC.1]
  have hv1 : v x0 = 1 := by nlinarith [huC.1, hvC.1]
  rcases huC.2 hu1 with rfl
  rcases hvC.2 hv1 with rfl
  rfl

end Sub.S6196
