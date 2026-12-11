import Mathlib
import Audit.A1640

set_option autoImplicit false

namespace Sub.S1640h8

theorem solution : ¬ Audit.A1640.claim_8 := by
  intro hclaim
  have hfilter0 : ∀ T : Finset (Fin (2 * 1)),
      T.filter (fun y => (0 : Fin (2 * 1)) ≤ y) = T := by
    intro T
    apply Finset.filter_true_of_mem
    intro y hy
    exact Fin.zero_le y
  have hScat : Finset.univ.filter (fun i : Fin (2 * 1) => i.1 % 2 = 1) = {1} := by
    ext i
    fin_cases i <;> simp
  have hbasisC : Audit.A1640.isBasis (Audit.A1640.catalanMatroidStd 1) {1} := by
    refine ⟨?_, ?_⟩
    · intro x
      exact le_of_eq (by rw [hScat])
    · intro I hI hsub
      have hcard : I.card ≤ 1 := by
        have h0 := hI (0 : Fin (2 * 1))
        rw [hfilter0 I, hScat, hfilter0 ({1} : Finset (Fin (2 * 1)))] at h0
        simpa using h0
      exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hcard)).symm
  have hbasis0 : Audit.A1640.isBasis
      (Audit.A1640.schubertMatroid (2 * 1) {0}) {0} := by
    refine ⟨?_, ?_⟩
    · intro x
      exact le_refl _
    · intro I hI hsub
      have hcard : I.card ≤ 1 := by
        have h0 := hI (0 : Fin (2 * 1))
        rw [hfilter0 I, hfilter0 ({0} : Finset (Fin (2 * 1)))] at h0
        simpa using h0
      exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hcard)).symm
  have hupper : ∀ B : Finset (Fin (2 * 1)),
      Audit.A1640.isBasis (Audit.A1640.schubertMatroid (2 * 1) {0}) B →
      B.card ≤ 1 := by
    intro B hB
    have h0 := hB.1 (0 : Fin (2 * 1))
    rw [hfilter0 B, hfilter0 ({0} : Finset (Fin (2 * 1)))] at h0
    simpa using h0
  have hrank0 : Audit.A1640.matroidRank
      (Audit.A1640.schubertMatroid (2 * 1) {0}) = 1 := by
    apply le_antisymm
    · unfold Audit.A1640.matroidRank Audit.A1640.matroidRankFun
      apply Finset.sup_le
      intro B hB
      have hBbasis : Audit.A1640.isBasis
          (Audit.A1640.schubertMatroid (2 * 1) {0}) B := by
        have hB' := hB
        simp only [Audit.A1640.basesFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hB'
        exact hB'
      have hc := hupper B hBbasis
      simpa using hc
    · unfold Audit.A1640.matroidRank Audit.A1640.matroidRankFun
      have hmem : ({0} : Finset (Fin (2 * 1))) ∈
          Audit.A1640.basesFinset (Audit.A1640.schubertMatroid (2 * 1) {0}) := by
        simp only [Audit.A1640.basesFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hbasis0
      have hle : (Finset.univ ∩ ({0} : Finset (Fin (2 * 1)))).card ≤
          (Audit.A1640.basesFinset (Audit.A1640.schubertMatroid (2 * 1) {0})).sup
            (fun B => (Finset.univ ∩ B).card) :=
        Finset.le_sup (f := fun B : Finset (Fin (2 * 1)) => (Finset.univ ∩ B).card) hmem
      simpa using hle
  have hpC : Audit.A1640.basisVec {1} ∈
      Audit.A1640.matroidPolytope (Audit.A1640.catalanMatroidStd 1) := by
    show Audit.A1640.basisVec {1} ∈ convexHull ℝ
      {x : Fin (2 * 1) → ℝ | ∃ B : Finset (Fin (2 * 1)),
        Audit.A1640.isBasis (Audit.A1640.catalanMatroidStd 1) B ∧
        x = Audit.A1640.basisVec B}
    apply subset_convexHull
    exact ⟨{1}, hbasisC, rfl⟩
  have hfC : Audit.A1640.matroidIndicator
      (Audit.A1640.catalanMatroidStd 1) (Audit.A1640.basisVec {1}) = 1 := by
    simp only [Audit.A1640.matroidIndicator, Audit.A1640.setIndicator]
    rw [if_pos hpC]
  have hpnot : Audit.A1640.basisVec {1} ∉
      Audit.A1640.matroidPolytope (Audit.A1640.schubertMatroid (2 * 1) {0}) := by
    intro hm
    have hm' : Audit.A1640.basisVec {1} ∈ convexHull ℝ
        {z : Fin (2 * 1) → ℝ | ∃ B : Finset (Fin (2 * 1)),
          Audit.A1640.isBasis (Audit.A1640.schubertMatroid (2 * 1) {0}) B ∧
          z = Audit.A1640.basisVec B} := hm
    have hsub : {z : Fin (2 * 1) → ℝ | ∃ B : Finset (Fin (2 * 1)),
          Audit.A1640.isBasis (Audit.A1640.schubertMatroid (2 * 1) {0}) B ∧
          z = Audit.A1640.basisVec B} ⊆
        {z : Fin (2 * 1) → ℝ | z (1 : Fin (2 * 1)) = 0} := by
      intro z hz
      obtain ⟨B, hB, rfl⟩ := hz
      have hnot : (1 : Fin (2 * 1)) ∉ B := by
        by_contra hmem
        have hle := hB.1 (1 : Fin (2 * 1))
        have hR : (({0} : Finset (Fin (2 * 1))).filter
            (fun y => (1 : Fin (2 * 1)) ≤ y)).card = 0 := by decide
        rw [hR] at hle
        have hmemf : (1 : Fin (2 * 1)) ∈
            B.filter (fun y => (1 : Fin (2 * 1)) ≤ y) :=
          Finset.mem_filter.mpr ⟨hmem, le_refl (1 : Fin (2 * 1))⟩
        have hpos : 0 < (B.filter (fun y => (1 : Fin (2 * 1)) ≤ y)).card :=
          Finset.card_pos.mpr ⟨(1 : Fin (2 * 1)), hmemf⟩
        omega
      simp [Audit.A1640.basisVec, hnot]
    have hconv : Convex ℝ {z : Fin (2 * 1) → ℝ | z (1 : Fin (2 * 1)) = 0} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      have hev : (a • x + b • y) (1 : Fin (2 * 1)) =
          a * x (1 : Fin (2 * 1)) + b * y (1 : Fin (2 * 1)) := by
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hev, hx, hy]
      simp
    have hmem0 := convexHull_min hsub hconv hm'
    simp [Audit.A1640.basisVec] at hmem0
  have hy0 : Audit.A1640.matroidIndicator
      (Audit.A1640.schubertMatroid (2 * 1) {0})
      (Audit.A1640.basisVec {1}) = 0 := by
    simp only [Audit.A1640.matroidIndicator, Audit.A1640.setIndicator]
    rw [if_neg hpnot]
  have hzbound : ∀ z ∈ Audit.A1640.labeledMatroidPolytope 1 (2 * 1),
      z (Audit.A1640.basisVec {1}) ≤ 1 := by
    intro z hz
    have hz' : z ∈ convexHull ℝ
        {f : (Fin (2 * 1) → ℝ) → ℝ | ∃ M : Audit.A1640.FinMatroid (2 * 1),
          Audit.A1640.matroidRank M = 1 ∧
          f = Audit.A1640.matroidIndicator M} := hz
    have hsub : {f : (Fin (2 * 1) → ℝ) → ℝ | ∃ M : Audit.A1640.FinMatroid (2 * 1),
          Audit.A1640.matroidRank M = 1 ∧
          f = Audit.A1640.matroidIndicator M} ⊆
        {f : (Fin (2 * 1) → ℝ) → ℝ | f (Audit.A1640.basisVec {1}) ≤ 1} := by
      intro f hf
      obtain ⟨M, hr, rfl⟩ := hf
      show Audit.A1640.matroidIndicator M (Audit.A1640.basisVec {1}) ≤ 1
      simp only [Audit.A1640.matroidIndicator, Audit.A1640.setIndicator]
      split_ifs <;> norm_num
    have hconv : Convex ℝ
        {f : (Fin (2 * 1) → ℝ) → ℝ | f (Audit.A1640.basisVec {1}) ≤ 1} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      have hev : (a • x + b • y) (Audit.A1640.basisVec {1}) =
          a * x (Audit.A1640.basisVec {1}) +
            b * y (Audit.A1640.basisVec {1}) := by
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hev]
      have h1 : a * x (Audit.A1640.basisVec {1}) ≤ a := by
        simpa using mul_le_mul_of_nonneg_left hx ha
      have h2 : b * y (Audit.A1640.basisVec {1}) ≤ b := by
        simpa using mul_le_mul_of_nonneg_left hy hb
      linarith
    exact convexHull_min hsub hconv hz'
  have hymem : Audit.A1640.matroidIndicator
        (Audit.A1640.schubertMatroid (2 * 1) {0}) ∈
      Audit.A1640.labeledMatroidPolytope 1 (2 * 1) := by
    show Audit.A1640.matroidIndicator
        (Audit.A1640.schubertMatroid (2 * 1) {0}) ∈ convexHull ℝ
      {f : (Fin (2 * 1) → ℝ) → ℝ | ∃ M : Audit.A1640.FinMatroid (2 * 1),
        Audit.A1640.matroidRank M = 1 ∧
        f = Audit.A1640.matroidIndicator M}
    apply subset_convexHull
    exact ⟨Audit.A1640.schubertMatroid (2 * 1) {0}, hrank0, rfl⟩
  obtain ⟨-, hrel⟩ := (hclaim 1 (by norm_num)).2
  obtain ⟨z, hzmem, t, ht0, ht1, heq⟩ := hrel _ hymem
  have hpt := congrFun heq (Audit.A1640.basisVec {1})
  simp [hfC, hy0] at hpt
  have hzle := hzbound z hzmem
  have hmul : t * z (Audit.A1640.basisVec {1}) ≤ t := by
    simpa using mul_le_mul_of_nonneg_left hzle ht0.le
  linarith

end Sub.S1640h8
