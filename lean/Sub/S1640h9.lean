import Mathlib
import Audit.A1640

set_option autoImplicit false

namespace Sub.S1640h9

open Audit.A1640

theorem solution : ¬ Audit.A1640.claim_9 := by
  intro hclaim
  obtain ⟨-, hext⟩ := hclaim 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  have hext2 : isRelInterior (labeledMatroidPolytope 1 2)
      (matroidIndicator (catalanMatroid 1 1 1)) := hext
  obtain ⟨hxP, hextend⟩ := hext2
  set mid : Fin 2 → ℝ := fun _ => (1 : ℝ) / 2 with hmiddef
  have hfin2 : ∀ y : Fin 2, y = 0 ∨ y = 1 := by
    intro y
    have hlt : y.val < 2 := y.2
    have hv : y.val = 0 ∨ y.val = 1 := by omega
    rcases hv with hv | hv
    · left
      apply Fin.ext
      simp [hv]
    · right
      apply Fin.ext
      simp [hv]
  have hf0 : ∀ J : Finset (Fin 2), J.filter (fun y => (0 : Fin 2) ≤ y) = J := by
    intro J
    apply Finset.filter_true_of_mem
    intro y _
    omega
  have hM0indep : ∀ I : Finset (Fin 2),
      (schubertMatroid 2 {(0 : Fin 2)}).indep I ↔ I.card ≤ 1 ∧ (1 : Fin 2) ∉ I := by
    intro I
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have h0 := h 0
        simpa [hf0] using h0
      · intro hmem
        have h1 := h 1
        have hpos : 0 < (I.filter (fun y => (1 : Fin 2) ≤ y)).card :=
          Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨hmem, le_refl _⟩⟩
        have hR : (({(0 : Fin 2)} : Finset (Fin 2)).filter
            (fun y => (1 : Fin 2) ≤ y)).card = 0 := by decide
        rw [hR] at h1
        omega
    · rintro ⟨hcard, hnot⟩ x
      rcases hfin2 x with rfl | rfl
      · simpa [hf0] using hcard
      · have hf : I.filter (fun y => (1 : Fin 2) ≤ y) = ∅ := by
          apply Finset.filter_false_of_mem
          intro y hyI hy
          have hv : y.val = 1 := by
            have hlt : y.val < 2 := y.2
            omega
          have hy1 : y = 1 := by
            apply Fin.ext
            simp [hv]
          subst hy1
          exact hnot hyI
        rw [hf, Finset.card_empty]
        exact Nat.zero_le _
  have h0indep : (schubertMatroid 2 {(0 : Fin 2)}).indep {(0 : Fin 2)} := by
    rw [hM0indep {(0 : Fin 2)}]
    refine ⟨le_of_eq (Finset.card_singleton _), by decide⟩
  have hM0basis : ∀ B : Finset (Fin 2),
      isBasis (schubertMatroid 2 {(0 : Fin 2)}) B ↔ B = {(0 : Fin 2)} := by
    intro B
    constructor
    · intro hB
      obtain ⟨hindep, hmax⟩ := hB
      obtain ⟨hcard, hnot⟩ := (hM0indep B).mp hindep
      have hne : B.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        have hcontra := hmax {(0 : Fin 2)} h0indep (Finset.empty_subset _)
        simp at hcontra
      obtain ⟨a, haB⟩ := hne
      have ha0 : a = 0 := by
        rcases hfin2 a with h | h
        · exact h
        · subst h
          exact absurd haB hnot
      have h0mem : (0 : Fin 2) ∈ B := by
        rw [ha0] at haB
        exact haB
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨h0mem, ?_⟩
      intro y hyB
      rcases hfin2 y with h | h
      · exact h
      · subst h
        exact absurd hyB hnot
    · intro hB
      subst hB
      refine ⟨?_, ?_⟩
      · exact h0indep
      · intro I hI hsub
        obtain ⟨hcard, hnot⟩ := (hM0indep I).mp hI
        apply Finset.eq_singleton_iff_unique_mem.mpr
        constructor
        · apply hsub
          simp
        · intro y hyI
          rcases hfin2 y with h | h
          · exact h
          · subst h
            exact absurd hyI hnot
  have hM0rank : matroidRank (schubertMatroid 2 {(0 : Fin 2)}) = 1 := by
    have hbases : basesFinset (schubertMatroid 2 {(0 : Fin 2)}) =
        {{(0 : Fin 2)}} := by
      ext B
      simp [basesFinset, hM0basis B]
    simp [matroidRank, matroidRankFun, hbases]
  have hmidnot : mid ∉ matroidPolytope (schubertMatroid 2 {(0 : Fin 2)}) := by
    have hset : {x : Fin 2 → ℝ | ∃ B : Finset (Fin 2),
        isBasis (schubertMatroid 2 {(0 : Fin 2)}) B ∧ x = basisVec B} =
        {basisVec {(0 : Fin 2)}} := by
      ext x
      constructor
      · rintro ⟨B, hB, rfl⟩
        rw [hM0basis B] at hB
        subst hB
        simp
      · intro hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨{(0 : Fin 2)}, (hM0basis {(0 : Fin 2)}).mpr rfl, rfl⟩
    rw [matroidPolytope, hset, convexHull_singleton]
    intro hmem
    have heq : mid = basisVec {(0 : Fin 2)} := Set.mem_singleton_iff.mp hmem
    have h1 := congrFun heq 1
    norm_num [hmiddef, basisVec] at h1
  have hy0mid : matroidIndicator (schubertMatroid 2 {(0 : Fin 2)}) mid = 0 := by
    simp [matroidIndicator, setIndicator, hmidnot]
  have hScat : catalanSet 1 1 1 = {(1 : Fin 2)} := by
    ext i
    rcases hfin2 i with rfl | rfl <;> simp [catalanSet]
  have hCatIndep : ∀ I : Finset (Fin 2),
      (catalanMatroid 1 1 1).indep I ↔ I.card ≤ 1 := by
    intro I
    constructor
    · intro h
      have h0 := h (0 : Fin 2)
      rw [hScat] at h0
      simpa [hf0] using h0
    · intro hcard x
      rw [hScat]
      rcases hfin2 x with rfl | rfl
      · simpa [hf0] using hcard
      · have hle1 : (I.filter (fun y => (1 : Fin 2) ≤ y)).card ≤ I.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have hR : (({(1 : Fin 2)} : Finset (Fin 2)).filter
            (fun y => (1 : Fin 2) ≤ y)).card = 1 := by decide
        calc (I.filter (fun y => (1 : Fin 2) ≤ y)).card ≤ I.card := hle1
          _ ≤ 1 := hcard
          _ = (({(1 : Fin 2)} : Finset (Fin 2)).filter
              (fun y => (1 : Fin 2) ≤ y)).card := hR.symm
  have hCatBasis : ∀ a : Fin 2, isBasis (catalanMatroid 1 1 1) {a} := by
    intro a
    refine ⟨?_, ?_⟩
    · exact (hCatIndep {a}).mpr (le_of_eq (Finset.card_singleton a))
    · intro I hI hsub
      have hcard := (hCatIndep I).mp hI
      have haI : a ∈ I := hsub (by simp)
      have hpos : 0 < I.card := Finset.card_pos.mpr ⟨a, haI⟩
      have hcardeq : I.card = 1 := by omega
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcardeq
      have hab : a = b := by
        have hmem := haI
        rw [hb] at hmem
        simpa using hmem
      rw [hb]
      congr 1
      exact hab.symm
  have hmidCatIn : mid ∈ matroidPolytope (catalanMatroid 1 1 1) := by
    have hv0 : basisVec {(0 : Fin 2)} ∈ matroidPolytope (catalanMatroid 1 1 1) := by
      apply subset_convexHull
      exact ⟨{(0 : Fin 2)}, hCatBasis 0, rfl⟩
    have hv1 : basisVec {(1 : Fin 2)} ∈ matroidPolytope (catalanMatroid 1 1 1) := by
      apply subset_convexHull
      exact ⟨{(1 : Fin 2)}, hCatBasis 1, rfl⟩
    have hmidEq : mid = ((1 : ℝ) / 2) • basisVec {(0 : Fin 2)} +
        ((1 : ℝ) / 2) • basisVec {(1 : Fin 2)} := by
      funext i
      rcases hfin2 i with rfl | rfl <;>
        simp [hmiddef, basisVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> norm_num
    rw [hmidEq]
    exact convex_convexHull ℝ _ hv0 hv1 (by norm_num) (by norm_num) (by norm_num)
  have hCatmid : matroidIndicator (catalanMatroid 1 1 1) mid = 1 := by
    simp [matroidIndicator, setIndicator, hmidCatIn]
  have hy0P : matroidIndicator (schubertMatroid 2 {(0 : Fin 2)}) ∈
      labeledMatroidPolytope 1 2 := by
    apply subset_convexHull
    exact ⟨schubertMatroid 2 {(0 : Fin 2)}, hM0rank, rfl⟩
  have hbound : ∀ z ∈ labeledMatroidPolytope 1 2, z mid ≤ 1 := by
    intro z hz
    unfold labeledMatroidPolytope at hz
    have hgen : {f : (Fin 2 → ℝ) → ℝ | ∃ M : FinMatroid 2,
        matroidRank M = 1 ∧ f = matroidIndicator M} ⊆
        {f : (Fin 2 → ℝ) → ℝ | f mid ≤ 1} := by
      rintro f ⟨M, -, rfl⟩
      show matroidIndicator M mid ≤ 1
      unfold matroidIndicator setIndicator
      split_ifs <;> norm_num
    have hconv : Convex ℝ {f : (Fin 2 → ℝ) → ℝ | f mid ≤ 1} := by
      intro f hf g hg a b ha hb hab
      show (a • f + b • g) mid ≤ 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : a * (f mid) ≤ a * 1 := mul_le_mul_of_nonneg_left hf ha
      have h2 : b * (g mid) ≤ b * 1 := mul_le_mul_of_nonneg_left hg hb
      simp only [mul_one] at h1 h2
      linarith
    have hz2 := convexHull_min hgen hconv hz
    exact hz2
  obtain ⟨z, hzP, θ, hθ0, hθ1, heq⟩ :=
    hextend (matroidIndicator (schubertMatroid 2 {(0 : Fin 2)})) hy0P
  have heqmid := congrFun heq mid
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hCatmid, hy0mid,
    mul_zero, add_zero] at heqmid
  have hzle := hbound z hzP
  have hleθ : θ * (z mid) ≤ θ * 1 := mul_le_mul_of_nonneg_left hzle hθ0.le
  simp only [mul_one] at hleθ
  linarith

end Sub.S1640h9
