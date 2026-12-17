import Mathlib
import Audit.A2948
import Audit.A2948s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2948s3

private lemma commutator_eq_commSubgroup (G : Type) [Group G] :
    commutator G = Audit.A2948s3.CommSubgroup G := by
  apply le_antisymm
  · apply Subgroup.commutator_le.mpr
    intro g _ h _
    exact Subgroup.subset_closure ⟨g, h, rfl⟩
  · rw [Audit.A2948s3.CommSubgroup, Subgroup.closure_le]
    rintro x ⟨g, h, rfl⟩
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)

private lemma mem_wordBallNat_iff {G : Type} [Group G] [DecidableEq G]
    (S : Finset G) (n : ℕ) (g : G) :
    g ∈ Audit.A2948.wordBallNat S n ↔
      ∃ l : List G, (∀ x ∈ l, x ∈ S) ∧ l.prod = g ∧ l.length ≤ n := by
  induction n generalizing g with
  | zero =>
    constructor
    · intro hg
      simp only [Audit.A2948.wordBallNat, Finset.mem_singleton] at hg
      exact ⟨[], fun _ hx => by simp at hx, hg.symm, Nat.zero_le 0⟩
    · rintro ⟨l, _, hlp, hlen⟩
      cases l with
      | nil =>
        simp only [List.prod_nil] at hlp
        rw [← hlp]
        simp [Audit.A2948.wordBallNat]
      | cons _ _ => cases hlen
  | succ n ih =>
    constructor
    · intro hg
      simp only [Audit.A2948.wordBallNat, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_image] at hg
      rcases hg with hg | ⟨x, hx, s, hs, rfl⟩
      · rcases (ih g).mp hg with ⟨l, hlS, hlp, hlen⟩
        exact ⟨l, hlS, hlp, Nat.le_succ_of_le hlen⟩
      · rcases (ih x).mp hx with ⟨l, hlS, hlp, hlen⟩
        refine ⟨l ++ [s], ?_, ?_, ?_⟩
        · intro y hy
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hlS y hy
          · exact hs
        · simp [hlp]
        · simp only [List.length_append, List.length_singleton]
          exact Nat.succ_le_succ hlen
    · rintro ⟨l, hlS, hlp, hlen⟩
      cases hrev : l.reverse with
      | nil =>
        have hl : l = [] := by simpa using congrArg List.reverse hrev
        subst hl
        apply Finset.mem_union_left
        exact (ih g).mpr ⟨[], hlS, hlp, Nat.zero_le n⟩
      | cons s r =>
        have hl : l = r.reverse ++ [s] := by
          simpa using congrArg List.reverse hrev
        subst hl
        have hlen' : r.reverse.length ≤ n := by
          simp only [List.length_append, List.length_singleton] at hlen
          exact Nat.le_of_succ_le_succ hlen
        have hs : s ∈ S := hlS s (by simp)
        have hrS : ∀ x ∈ r.reverse, x ∈ S := fun x hx => hlS x (by simp [hx])
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨r.reverse.prod, (ih r.reverse.prod).mpr ⟨r.reverse, hrS, rfl, hlen'⟩, ?_⟩
        rw [Finset.mem_image]
        exact ⟨s, hs, by simpa using hlp⟩

private lemma mem_wordBall_iff {G : Type} [Group G] [DecidableEq G]
    (S : Finset G) (R : ℝ) (g : G) :
    g ∈ Audit.A2948.wordBall S R ↔ g ∈ Audit.A2948s3.WordBall (S : Set G) R := by
  unfold Audit.A2948.wordBall Audit.A2948s3.WordBall
  simp only [Set.mem_setOf_eq]
  split_ifs with hR
  · rw [mem_wordBallNat_iff]
    constructor
    · rintro ⟨l, hlS, hlp, hlen⟩
      exact ⟨l, fun x hx => hlS x hx, hlp, (Nat.le_floor_iff hR).mp hlen⟩
    · rintro ⟨l, hlS, hlp, hlen⟩
      exact ⟨l, fun x hx => hlS x hx, hlp, (Nat.le_floor_iff hR).mpr hlen⟩
  · constructor
    · intro hg
      simp at hg
    · rintro ⟨l, _, _, hlen⟩
      cases hR (le_trans (Nat.cast_nonneg l.length) hlen)

private lemma card_wordBall_eq {G : Type} [Group G] [DecidableEq G]
    (S : Finset G) (R : ℝ) :
    Nat.card {g : G // g ∈ Audit.A2948s3.WordBall (S : Set G) R} =
      (Audit.A2948.wordBall S R).card := by
  have e : {g : G // g ∈ Audit.A2948s3.WordBall (S : Set G) R} ≃
      ↥(Audit.A2948.wordBall S R) :=
    { toFun := fun x => ⟨x.1, (mem_wordBall_iff S R x.1).mpr x.2⟩
      invFun := fun x => ⟨x.1, (mem_wordBall_iff S R x.1).mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma list_prod_mem_closure {G : Type} [Group G] (S : Set G) (l : List G)
    (hl : ∀ x ∈ l, x ∈ S) : l.prod ∈ Subgroup.closure S := by
  induction l with
  | nil => exact (Subgroup.closure S).one_mem
  | cons a t ih =>
    exact (Subgroup.closure S).mul_mem
      (Subgroup.subset_closure (hl a (by simp)))
      (ih (fun x hx => hl x (by simp [hx])))

private lemma card_wordBall_inter_eq {G : Type} [Group G] [DecidableEq G]
    (S' : Finset G) (H : Subgroup G) (hH : Subgroup.closure (S' : Set G) = H) (R : ℝ) :
    Nat.card {g : G // g ∈ H ∧ g ∈ Audit.A2948s3.WordBall (S' : Set G) R} =
      (Audit.A2948.wordBall S' R).card := by
  have hsub : ∀ g, g ∈ Audit.A2948s3.WordBall (S' : Set G) R → g ∈ H := by
    intro g ⟨l, hlS, hlp, _⟩
    rw [← hH, ← hlp]
    exact list_prod_mem_closure (S' : Set G) l hlS
  have e : {g : G // g ∈ H ∧ g ∈ Audit.A2948s3.WordBall (S' : Set G) R} ≃
      ↥(Audit.A2948.wordBall S' R) :=
    { toFun := fun x => ⟨x.1, (mem_wordBall_iff S' R x.1).mpr x.2.2⟩
      invFun := fun x =>
        ⟨x.1, hsub x.1 ((mem_wordBall_iff S' R x.1).mp x.2),
          (mem_wordBall_iff S' R x.1).mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem solution : Audit.A2948.claim_3 ↔ Audit.A2948s3.claim_1 := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro d κ R₀ G _ S hd hκ0 hκ1 hR₀ hGrowth
    letI : DecidableEq G := Classical.decEq G
    rcases hGrowth with ⟨⟨hfin, hne, hinv, hclos⟩, hcard⟩
    let S₀ : Finset G := hfin.toFinset
    have hcoe : (S₀ : Set G) = S := hfin.coe_toFinset
    have hRD : Audit.A2948.IsRDGrowth S₀ R₀ d := by
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rcases hne with ⟨x, hx⟩
        exact ⟨x, hfin.mem_toFinset.mpr hx⟩
      · intro s hs
        exact hfin.mem_toFinset.mpr (hinv s (hfin.mem_toFinset.mp hs))
      · rw [hcoe]
        exact hclos
      · rw [← card_wordBall_eq S₀ R₀, hcoe]
        exact hcard
    rcases hC d κ R₀ hd hκ0 hκ1 hR₀ G S₀ hRD with
      ⟨S'₀, hS'fg, hS'clos, hS'conj, hS'inf, hS'growth⟩
    refine ⟨(S'₀ : Set G), ?_, ?_, ?_, ?_⟩
    · rw [hS'clos, commutator_eq_commSubgroup]
    · intro s' hs'
      rcases hS'conj s' (Finset.mem_coe.mp hs') with ⟨e, he, e', he', g, hg, rfl⟩
      refine ⟨g, e, e', hfin.mem_toFinset.mp he, hfin.mem_toFinset.mp he', ?_, rfl⟩
      rw [← hcoe]
      exact (mem_wordBall_iff S₀ _ g).mp hg
    · intro s' hs'
      rw [← hcoe]
      exact (mem_wordBall_iff S₀ _ s').mp (hS'inf.2.2 s' (Finset.mem_coe.mp hs'))
    · refine ⟨S'₀.finite_toSet, Finset.coe_nonempty.mpr hS'fg.1, hS'fg.2, ?_, ?_⟩
      · rw [hS'clos, commutator_eq_commSubgroup]
      · rw [card_wordBall_inter_eq S'₀ (Audit.A2948s3.CommSubgroup G)
          (by rw [hS'clos, commutator_eq_commSubgroup]) (R₀ ^ (1 - κ))]
        exact hS'growth.2
  · rintro ⟨C, hC⟩
    refine ⟨max C 1, ?_⟩
    intro d κ R₀ hd hκ0 hκ1 hR₀ G _ _ S hRD
    have hCM : C ≤ max C 1 := le_max_left C 1
    have h1M : 1 ≤ max C 1 := le_max_right C 1
    have hd0 : 0 < d := lt_of_lt_of_le zero_lt_one hd
    have hM0 : 0 < max C 1 := lt_of_lt_of_le zero_lt_one h1M
    have hrpow_pos : 0 < d ^ (C / κ) := Real.rpow_pos_of_pos hd0 (C / κ)
    have hrpow_le : d ^ (C / κ) ≤ d ^ (max C 1 / κ) :=
      Real.rpow_le_rpow_of_exponent_le hd (div_le_div_of_nonneg_right hCM (le_of_lt hκ0))
    have hR₀' : C * d ^ (C / κ) ≤ R₀ :=
      le_trans (le_trans (mul_le_mul_of_nonneg_right hCM (le_of_lt hrpow_pos))
        (mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hM0))) hR₀
    have hone_rpow : 1 ≤ d ^ (max C 1 / κ) :=
      Real.one_le_rpow hd (div_nonneg (le_of_lt hM0) (le_of_lt hκ0))
    have hone_mul : 1 ≤ max C 1 * d ^ (max C 1 / κ) :=
      le_trans (by rw [mul_one]; exact h1M)
        (mul_le_mul_of_nonneg_left hone_rpow (le_of_lt hM0))
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_trans hone_mul hR₀)
    have hR₀κ_pos : 0 < R₀ ^ κ := Real.rpow_pos_of_pos hR₀_pos κ
    have hGrowth : Audit.A2948s3.IsGrowthGroup (S : Set G) R₀ d := by
      refine ⟨⟨S.finite_toSet, Finset.coe_nonempty.mpr hRD.1.1.1, hRD.1.1.2, hRD.1.2⟩, ?_⟩
      rw [card_wordBall_eq S R₀]
      exact hRD.2
    rcases hC d κ R₀ G (S : Set G) hd hκ0 hκ1 hR₀' hGrowth with
      ⟨S', hS'clos, hS'conj, hS'inf, hfin, hne, hinv, hclos2, hcard2⟩
    let S'₀ : Finset G := hfin.toFinset
    have hcoe : (S'₀ : Set G) = S' := hfin.coe_toFinset
    have hfg : Audit.A2948.IsFinGenSubgroup S'₀ := by
      refine ⟨?_, ?_⟩
      · rcases hne with ⟨x, hx⟩
        exact ⟨x, hfin.mem_toFinset.mpr hx⟩
      · intro s hs
        exact hfin.mem_toFinset.mpr (hinv s (hfin.mem_toFinset.mp hs))
    refine ⟨S'₀, hfg, ?_, ?_, ?_, ?_⟩
    · rw [hcoe, hS'clos, commutator_eq_commSubgroup]
    · intro x hx
      rcases hS'conj x (hfin.mem_toFinset.mp hx) with ⟨g, e, e', he, he', hg, rfl⟩
      exact ⟨e, he, e', he', g, (mem_wordBall_iff S _ g).mpr hg, rfl⟩
    · refine ⟨hR₀κ_pos, hfg, ?_⟩
      intro s' hs'
      exact (mem_wordBall_iff S _ s').mpr (hS'inf (hfin.mem_toFinset.mp hs'))
    · refine ⟨hfg, ?_⟩
      rw [← card_wordBall_inter_eq S'₀ (Audit.A2948s3.CommSubgroup G)
        (by rw [hcoe, hS'clos]) (R₀ ^ (1 - κ)), hcoe]
      exact hcard2

end Sub.S2948s3
