import Mathlib.Analysis.Convex.Extreme
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4508

open scoped Classical

structure FinMatroid (N : ℕ) where
  indep : Finset (Fin N) → Prop
  empty_indep : indep ∅
  subset_indep : ∀ {I J : Finset (Fin N)}, I ⊆ J → indep J → indep I
  exchange : ∀ {I J : Finset (Fin N)}, indep I → indep J → I.card < J.card →
    ∃ j ∈ J \ I, indep (insert j I)

def isBasis {N : ℕ} (M : FinMatroid N) (B : Finset (Fin N)) : Prop :=
  M.indep B ∧ ∀ I : Finset (Fin N), M.indep I → B ⊆ I → I = B

noncomputable def basesFinset {N : ℕ} (M : FinMatroid N) : Finset (Finset (Fin N)) :=
  Finset.univ.filter (fun B => isBasis M B)

noncomputable def matroidRankFun {N : ℕ} (M : FinMatroid N) (T : Finset (Fin N)) : ℕ :=
  (basesFinset M).sup (fun B => (T ∩ B).card)

noncomputable def matroidRank {N : ℕ} (M : FinMatroid N) : ℕ :=
  matroidRankFun M Finset.univ

def matroidIso {N : ℕ} (M1 M2 : FinMatroid N) : Prop :=
  ∃ σ : Equiv.Perm (Fin N), ∀ I : Finset (Fin N), M1.indep I ↔ M2.indep (I.map σ.toEmbedding)

def castMatroid {N1 N2 : ℕ} (h : N1 = N2) (M : FinMatroid N1) : FinMatroid N2 :=
  h ▸ M

def emptyMatroid : FinMatroid 0 where
  indep _ := True
  empty_indep := trivial
  subset_indep := fun _ _ => trivial
  exchange := by
    intro I J _ _ hcard
    have hI : I = ∅ := Subsingleton.elim I ∅
    have hJ : J = ∅ := Subsingleton.elim J ∅
    simp [hI, hJ] at hcard

def uniformMatroid (k N : ℕ) : FinMatroid N where
  indep I := I.card ≤ k
  empty_indep := by simp
  subset_indep := by
    intro I J hIJ hJ
    exact le_trans (Finset.card_le_card hIJ) hJ
  exchange := by
    intro I J _ hJ hcard
    have hne : (J \ I).Nonempty := Finset.sdiff_nonempty.mpr (fun hJI =>
      not_le_of_gt hcard (Finset.card_le_card hJI))
    obtain ⟨j, hj⟩ := hne
    refine ⟨j, hj, ?_⟩
    have hjI : j ∉ I := (Finset.mem_sdiff.mp hj).2
    rw [Finset.card_insert_of_notMem hjI]
    exact le_trans (Nat.succ_le_of_lt hcard) hJ

def schubertMatroid (N : ℕ) (S : Finset (Fin N)) : FinMatroid N where
  indep I := ∀ x : Fin N, (I.filter (fun y => x ≤ y)).card ≤ (S.filter (fun y => x ≤ y)).card
  empty_indep := by
    intro x
    simp
  subset_indep := by
    intro I J hIJ hJ x
    exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hIJ)) (hJ x)
  exchange := by
    intro I J hI hJ hcard
    have hne : (J \ I).Nonempty := Finset.sdiff_nonempty.mpr (fun hJI =>
      not_le_of_gt hcard (Finset.card_le_card hJI))
    refine ⟨(J \ I).min' hne, Finset.min'_mem (J \ I) hne, ?_⟩
    intro x
    set j := (J \ I).min' hne
    have hjI : j ∉ I := (Finset.mem_sdiff.mp (Finset.min'_mem (J \ I) hne)).2
    by_cases hxj : x ≤ j
    · have hlt_sub : J.filter (fun y => ¬ x ≤ y) ⊆ I.filter (fun y => ¬ x ≤ y) := by
        intro y hy
        rw [Finset.mem_filter] at hy ⊢
        refine ⟨?_, hy.2⟩
        by_contra hyI
        have hyJI : y ∈ J \ I := Finset.mem_sdiff.mpr ⟨hy.1, hyI⟩
        have hjle : j ≤ y := Finset.min'_le (J \ I) y hyJI
        exact hy.2 (le_trans hxj hjle)
      have hlt_card : (J.filter (fun y => ¬ x ≤ y)).card ≤ (I.filter (fun y => ¬ x ≤ y)).card :=
        Finset.card_le_card hlt_sub
      have hI_split := Finset.card_filter_add_card_filter_not (s := I) (p := fun y => x ≤ y)
      have hJ_split := Finset.card_filter_add_card_filter_not (s := J) (p := fun y => x ≤ y)
      have hlt_tail : (I.filter (fun y => x ≤ y)).card < (J.filter (fun y => x ≤ y)).card := by
        omega
      have hle_S : (I.filter (fun y => x ≤ y)).card + 1 ≤ (S.filter (fun y => x ≤ y)).card :=
        Nat.succ_le_of_lt (lt_of_lt_of_le hlt_tail (hJ x))
      simp only [Finset.filter_insert, hxj, ↓reduceIte]
      rw [Finset.card_insert_of_notMem]
      · exact hle_S
      · simp [hjI]
    · simp only [Finset.filter_insert, hxj, ↓reduceIte]
      exact hI x

def directSumMatroid {N1 N2 : ℕ} (M1 : FinMatroid N1) (M2 : FinMatroid N2) :
    FinMatroid (N1 + N2) where
  indep I :=
    M1.indep (Finset.univ.filter (fun i : Fin N1 => Fin.castAdd N2 i ∈ I)) ∧
    M2.indep (Finset.univ.filter (fun j : Fin N2 => Fin.natAdd N1 j ∈ I))
  empty_indep := by
    constructor
    · simpa using M1.empty_indep
    · simpa using M2.empty_indep
  subset_indep := by
    intro I J hIJ hJ
    constructor
    · refine M1.subset_indep ?_ hJ.1
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hIJ hi.2⟩
    · refine M2.subset_indep ?_ hJ.2
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hIJ hj.2⟩
  exchange := by
    intro I J hI hJ hcard
    set I1 := Finset.univ.filter (fun i : Fin N1 => Fin.castAdd N2 i ∈ I)
    set I2 := Finset.univ.filter (fun j : Fin N2 => Fin.natAdd N1 j ∈ I)
    set J1 := Finset.univ.filter (fun i : Fin N1 => Fin.castAdd N2 i ∈ J)
    set J2 := Finset.univ.filter (fun j : Fin N2 => Fin.natAdd N1 j ∈ J)
    have hsplit : ∀ K : Finset (Fin (N1 + N2)),
        (Finset.univ.filter (fun i : Fin N1 => Fin.castAdd N2 i ∈ K)).card +
        (Finset.univ.filter (fun j : Fin N2 => Fin.natAdd N1 j ∈ K)).card = K.card := by
      intro K
      have hdisj : Disjoint
          ((Finset.univ.filter (fun i : Fin N1 => Fin.castAdd N2 i ∈ K)).map (Fin.castAddEmb N2))
          ((Finset.univ.filter (fun j : Fin N2 => Fin.natAdd N1 j ∈ K)).map (Fin.natAddEmb N1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨j, _, hEq⟩
        have hlt : i.1 < N1 := i.2
        have hv : i.1 = N1 + j.1 := congrArg Fin.val hEq.symm
        omega
      have hunion :
          ((Finset.univ.filter (fun i : Fin N1 => Fin.castAdd N2 i ∈ K)).map (Fin.castAddEmb N2)) ∪
          ((Finset.univ.filter (fun j : Fin N2 => Fin.natAdd N1 j ∈ K)).map (Fin.natAddEmb N1)) = K := by
        ext x
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
          · exact hi
          · exact hj
        · intro hx
          by_cases hlt : x.1 < N1
          · left
            refine ⟨⟨x.1, hlt⟩, ?_, ?_⟩
            · convert hx using 1
              ext
              rfl
            · ext
              rfl
          · right
            refine ⟨⟨x.1 - N1, by omega⟩, ?_, ?_⟩
            · convert hx using 1
              ext
              change N1 + (x.1 - N1) = x.1
              omega
            · ext
              change N1 + (x.1 - N1) = x.1
              omega
      calc
        (Finset.univ.filter (fun i : Fin N1 => Fin.castAdd N2 i ∈ K)).card +
            (Finset.univ.filter (fun j : Fin N2 => Fin.natAdd N1 j ∈ K)).card
            = (((Finset.univ.filter (fun i : Fin N1 => Fin.castAdd N2 i ∈ K)).map (Fin.castAddEmb N2)) ∪
              ((Finset.univ.filter (fun j : Fin N2 => Fin.natAdd N1 j ∈ K)).map (Fin.natAddEmb N1))).card := by
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
        _ = K.card := by rw [hunion]
    have hIcard : I1.card + I2.card = I.card := hsplit I
    have hJcard : J1.card + J2.card = J.card := hsplit J
    by_cases h1 : I1.card < J1.card
    · obtain ⟨i, hi, hi_ind⟩ := M1.exchange hI.1 hJ.1 h1
      rw [Finset.mem_sdiff] at hi
      refine ⟨Fin.castAdd N2 i, ?_, ?_, ?_⟩
      · rw [Finset.mem_sdiff]
        exact ⟨(Finset.mem_filter.mp hi.1).2, fun hmem => hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)⟩
      · convert hi_ind using 1
        ext a
        simp [I1, Fin.castAdd_inj]
      · convert hI.2 using 1
        ext b
        simp only [I2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro (hEq | hb)
          · exfalso
            have hv : (Fin.natAdd N1 b).1 = (Fin.castAdd N2 i).1 := congrArg Fin.val hEq
            simp at hv
            omega
          · exact hb
        · intro hb
          exact Or.inr hb
    · have h2 : I2.card < J2.card := by omega
      obtain ⟨j, hj, hj_ind⟩ := M2.exchange hI.2 hJ.2 h2
      rw [Finset.mem_sdiff] at hj
      refine ⟨Fin.natAdd N1 j, ?_, ?_, ?_⟩
      · rw [Finset.mem_sdiff]
        exact ⟨(Finset.mem_filter.mp hj.1).2, fun hmem => hj.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩)⟩
      · convert hI.1 using 1
        ext a
        simp only [I1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro (hEq | ha)
          · exfalso
            have hv : (Fin.castAdd N2 a).1 = (Fin.natAdd N1 j).1 := congrArg Fin.val hEq
            simp at hv
            omega
          · exact ha
        · intro ha
          exact Or.inr ha
      · convert hj_ind using 1
        ext b
        simp [I2, Fin.natAdd_inj]

def catalanMatroidStd (n : ℕ) : FinMatroid (2 * n) :=
  schubertMatroid (2 * n) (Finset.univ.filter (fun i : Fin (2 * n) => i.1 % 2 = 1))

def directSumUniformList : (L : List (ℕ × ℕ)) → FinMatroid (L.map Prod.snd).sum
  | [] => emptyMatroid
  | (k, m) :: rest => directSumMatroid (uniformMatroid k m) (directSumUniformList rest)

def isDirectSumOfUniform {N : ℕ} (M : FinMatroid N) : Prop :=
  ∃ (L : List (ℕ × ℕ)) (h : (L.map Prod.snd).sum = N),
    (∀ p ∈ L, p.1 ≤ p.2) ∧ matroidIso M (castMatroid h (directSumUniformList L))

def basisVec {N : ℕ} (B : Finset (Fin N)) : Fin N → ℝ :=
  fun i => if i ∈ B then 1 else 0

def matroidPolytope {N : ℕ} (M : FinMatroid N) : Set (Fin N → ℝ) :=
  convexHull ℝ {x : Fin N → ℝ | ∃ B : Finset (Fin N), isBasis M B ∧ x = basisVec B}

noncomputable def setIndicator {N : ℕ} (X : Set (Fin N → ℝ)) : (Fin N → ℝ) → ℝ :=
  fun x => if x ∈ X then 1 else 0

noncomputable def matroidIndicator {N : ℕ} (M : FinMatroid N) : (Fin N → ℝ) → ℝ :=
  setIndicator (matroidPolytope M)

noncomputable def symMatroidIndicator {N : ℕ} (M : FinMatroid N) : (Fin N → ℝ) → ℝ :=
  fun x => ((1 : ℝ) / (Nat.factorial N : ℝ)) *
    ∑ σ : Equiv.Perm (Fin N), matroidIndicator M (x ∘ σ)

def unlabeledMatroidPolytope (k N : ℕ) : Set ((Fin N → ℝ) → ℝ) :=
  convexHull ℝ {f : (Fin N → ℝ) → ℝ | ∃ M : FinMatroid N, matroidRank M = k ∧ f = symMatroidIndicator M}

def isRelInterior {V : Type*} [AddCommGroup V] [Module ℝ V] (P : Set V) (x : V) : Prop :=
  x ∈ P ∧ ∀ y ∈ P, ∃ z ∈ P, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ x = (1 - θ) • y + θ • z

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    symMatroidIndicator (catalanMatroidStd n) ∉
      (unlabeledMatroidPolytope n (2 * n)).extremePoints ℝ ∧
    isRelInterior
      (convexHull ℝ {f : (Fin (2 * n) → ℝ) → ℝ |
        ∃ M : FinMatroid (2 * n), matroidRank M = n ∧ isDirectSumOfUniform M ∧
          f = symMatroidIndicator M})
      (symMatroidIndicator (catalanMatroidStd n))

end Audit.A4508
