import Mathlib
import Audit.A1701

set_option autoImplicit false

namespace Sub.S2106

theorem solution : Audit.A1701.claim_4 := by
  intro α _ _ f hf0 hfmono hfsub
  have key : ∀ A B C : Finset α,
      (if f (A ∪ B) = 0 then (0 : ℝ)
        else (f ((A \ B) ∪ (B \ A)) - f ∅) / f (A ∪ B)) ≤
      (if f (A ∪ C) = 0 then (0 : ℝ)
        else (f ((A \ C) ∪ (C \ A)) - f ∅) / f (A ∪ C)) +
      (if f (C ∪ B) = 0 then (0 : ℝ)
        else (f ((C \ B) ∪ (B \ C)) - f ∅) / f (C ∪ B)) := by
    intro A B C
    -- Each J-term is nonnegative.
    have hJnn : ∀ X Z : Finset α, (0 : ℝ) ≤
        (if f (X ∪ Z) = 0 then (0 : ℝ)
          else (f ((X \ Z) ∪ (Z \ X)) - f ∅) / f (X ∪ Z)) := by
      intro X Z
      split_ifs with h
      · exact le_refl 0
      · exact div_nonneg
          (sub_nonneg.mpr (hfmono ∅ _ (Finset.empty_subset _))) (hf0 _)
    by_cases hy : f (A ∪ B) = 0
    · rw [if_pos hy]
      exact add_nonneg (hJnn A C) (hJnn C B)
    · -- Singleton diminishing returns from submodularity.
      have hdim_single : ∀ X Y : Finset α, X ⊆ Y → ∀ a : α,
          f (Y ∪ {a}) - f Y ≤ f (X ∪ {a}) - f X := by
        intro X Y hXY a
        by_cases ha : a ∈ Y
        · have e : Y ∪ {a} = Y :=
            Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr ha)
          rw [e]
          have hle : f X ≤ f (X ∪ {a}) :=
            hfmono X (X ∪ {a}) Finset.subset_union_left
          linarith
        · have hs := hfsub (X ∪ {a}) Y
          have eU : (X ∪ {a}) ∪ Y = Y ∪ {a} := by
            ext x
            simp only [Finset.mem_union, Finset.mem_singleton]
            tauto
          have eI : (X ∪ {a}) ∩ Y = X := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
            constructor
            · rintro ⟨hx, hxY⟩
              rcases hx with hx | hx
              · exact hx
              · exfalso
                apply ha
                rw [← hx]
                exact hxY
            · intro hx
              exact ⟨Or.inl hx, hXY hx⟩
          rw [eU, eI] at hs
          linarith
      -- Diminishing returns for an arbitrary added set.
      have hdim : ∀ X Y T : Finset α, X ⊆ Y →
          f (Y ∪ T) - f Y ≤ f (X ∪ T) - f X := by
        intro X Y T hXY
        induction T using Finset.induction with
        | empty => simp
        | insert a T ha ih =>
          have hstep := hdim_single (X ∪ T) (Y ∪ T)
            (Finset.union_subset_union hXY (Finset.Subset.refl T)) a
          have eX : X ∪ insert a T = (X ∪ T) ∪ {a} := by
            ext x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            tauto
          have eY : Y ∪ insert a T = (Y ∪ T) ∪ {a} := by
            ext x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            tauto
          rw [eX, eY]
          linarith
      have hypos : 0 < f (A ∪ B) := lt_of_le_of_ne (hf0 _) (Ne.symm hy)
      have hyU : f (A ∪ B) ≤ f (A ∪ B ∪ C) :=
        hfmono _ _ Finset.subset_union_left
      have hupos : 0 < f (A ∪ B ∪ C) := lt_of_lt_of_le hypos hyU
      have hACU : f (A ∪ C) ≤ f (A ∪ B ∪ C) := by
        apply hfmono
        intro x hx
        simp only [Finset.mem_union] at hx ⊢
        tauto
      have hBCU : f (C ∪ B) ≤ f (A ∪ B ∪ C) := by
        apply hfmono
        intro x hx
        simp only [Finset.mem_union] at hx ⊢
        tauto
      -- Lower bound for the first RHS term with common denominator f (A ∪ B ∪ C).
      have hterm1 : (f ((A \ C) ∪ (C \ A)) - f ∅) / f (A ∪ B ∪ C) ≤
          (if f (A ∪ C) = 0 then (0 : ℝ)
            else (f ((A \ C) ∪ (C \ A)) - f ∅) / f (A ∪ C)) := by
        by_cases h : f (A ∪ C) = 0
        · rw [if_pos h]
          have hPsub : (A \ C) ∪ (C \ A) ⊆ A ∪ C :=
            Finset.union_subset
              (Finset.sdiff_subset.trans Finset.subset_union_left)
              (Finset.sdiff_subset.trans Finset.subset_union_right)
          have hfP0 : f ((A \ C) ∪ (C \ A)) = 0 := by
            have hle := hfmono _ _ hPsub
            rw [h] at hle
            exact le_antisymm hle (hf0 _)
          have hfe0 : f ∅ = 0 := by
            have hle := hfmono ∅ ((A \ C) ∪ (C \ A)) (Finset.empty_subset _)
            rw [hfP0] at hle
            exact le_antisymm hle (hf0 _)
          rw [hfP0, hfe0]
          simp
        · rw [if_neg h]
          have hpos : 0 < f (A ∪ C) := lt_of_le_of_ne (hf0 _) (Ne.symm h)
          rw [div_le_div_iff₀ hupos hpos]
          exact mul_le_mul_of_nonneg_left hACU
            (sub_nonneg.mpr (hfmono ∅ _ (Finset.empty_subset _)))
      -- Lower bound for the second RHS term.
      have hterm2 : (f ((C \ B) ∪ (B \ C)) - f ∅) / f (A ∪ B ∪ C) ≤
          (if f (C ∪ B) = 0 then (0 : ℝ)
            else (f ((C \ B) ∪ (B \ C)) - f ∅) / f (C ∪ B)) := by
        by_cases h : f (C ∪ B) = 0
        · rw [if_pos h]
          have hPsub : (C \ B) ∪ (B \ C) ⊆ C ∪ B :=
            Finset.union_subset
              (Finset.sdiff_subset.trans Finset.subset_union_left)
              (Finset.sdiff_subset.trans Finset.subset_union_right)
          have hfP0 : f ((C \ B) ∪ (B \ C)) = 0 := by
            have hle := hfmono _ _ hPsub
            rw [h] at hle
            exact le_antisymm hle (hf0 _)
          have hfe0 : f ∅ = 0 := by
            have hle := hfmono ∅ ((C \ B) ∪ (B \ C)) (Finset.empty_subset _)
            rw [hfP0] at hle
            exact le_antisymm hle (hf0 _)
          rw [hfP0, hfe0]
          simp
        · rw [if_neg h]
          have hpos : 0 < f (C ∪ B) := lt_of_le_of_ne (hf0 _) (Ne.symm h)
          rw [div_le_div_iff₀ hupos hpos]
          exact mul_le_mul_of_nonneg_left hBCU
            (sub_nonneg.mpr (hfmono ∅ _ (Finset.empty_subset _)))
      -- Numerator bound via submodularity.
      have hnumU : f (((A \ C) ∪ (C \ A)) ∪ ((C \ B) ∪ (B \ C))) - f ∅ ≤
          (f ((A \ C) ∪ (C \ A)) - f ∅) + (f ((C \ B) ∪ (B \ C)) - f ∅) := by
        have hs := hfsub ((A \ C) ∪ (C \ A)) ((C \ B) ∪ (B \ C))
        have hge : f ∅ ≤ f (((A \ C) ∪ (C \ A)) ∩ ((C \ B) ∪ (B \ C))) :=
          hfmono ∅ _ (Finset.empty_subset _)
        linarith
      -- The symmetric difference A Δ B together with C1 sits inside the union above.
      have hsubSQ : ((A \ B) ∪ (B \ A)) ∪ (C \ (A ∪ B)) ⊆
          ((A \ C) ∪ (C \ A)) ∪ ((C \ B) ∪ (B \ C)) := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢
        tauto
      have hnum : f (((A \ B) ∪ (B \ A)) ∪ (C \ (A ∪ B))) - f ∅ ≤
          (f ((A \ C) ∪ (C \ A)) - f ∅) + (f ((C \ B) ∪ (B \ C)) - f ∅) := by
        have hle := hfmono _ _ hsubSQ
        linarith
      -- Diminishing returns with X = A Δ B, Y = A ∪ B, T = C1.
      have hSsub : (A \ B) ∪ (B \ A) ⊆ A ∪ B :=
        Finset.union_subset
          (Finset.sdiff_subset.trans Finset.subset_union_left)
          (Finset.sdiff_subset.trans Finset.subset_union_right)
      have hdimC1 := hdim ((A \ B) ∪ (B \ A)) (A ∪ B) (C \ (A ∪ B)) hSsub
      have hUeq : (A ∪ B) ∪ (C \ (A ∪ B)) = A ∪ B ∪ C := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
      rw [hUeq] at hdimC1
      -- Cross-multiplied ratio step.
      have hs_le_y : f ((A \ B) ∪ (B \ A)) ≤ f (A ∪ B) := hfmono _ _ hSsub
      have hcross : f ((A \ B) ∪ (B \ A)) * f (A ∪ B ∪ C) ≤
          f (((A \ B) ∪ (B \ A)) ∪ (C \ (A ∪ B))) * f (A ∪ B) := by
        have h1 := mul_le_mul_of_nonneg_left hdimC1 (hf0 (A ∪ B))
        have h2 := mul_le_mul_of_nonneg_right hs_le_y (sub_nonneg.mpr hyU)
        nlinarith
      have hfrac : (f ((A \ B) ∪ (B \ A)) - f ∅) / f (A ∪ B) ≤
          (f (((A \ B) ∪ (B \ A)) ∪ (C \ (A ∪ B))) - f ∅) / f (A ∪ B ∪ C) := by
        rw [div_le_div_iff₀ hypos hupos]
        have he := mul_le_mul_of_nonneg_left hyU (hf0 (∅ : Finset α))
        nlinarith
      have hmid : (f (((A \ B) ∪ (B \ A)) ∪ (C \ (A ∪ B))) - f ∅) / f (A ∪ B ∪ C) ≤
          ((f ((A \ C) ∪ (C \ A)) - f ∅) + (f ((C \ B) ∪ (B \ C)) - f ∅)) /
            f (A ∪ B ∪ C) :=
        (div_le_div_iff_of_pos_right hupos).mpr hnum
      rw [if_neg hy]
      have hadd := add_div (f ((A \ C) ∪ (C \ A)) - f ∅)
        (f ((C \ B) ∪ (B \ C)) - f ∅) (f (A ∪ B ∪ C))
      linarith
  exact key

end Sub.S2106
