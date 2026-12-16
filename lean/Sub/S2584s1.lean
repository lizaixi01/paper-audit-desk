import Mathlib
import Audit.A2584
import Audit.A2584s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2584s1

private lemma in01_iff_mem_Icc (x : ℝ) : Audit.A2584s1.In01 x ↔ x ∈ Set.Icc (0 : ℝ) 1 := by
  rfl

private lemma isTNorm_iff (T : ℝ → ℝ → ℝ) :
    Audit.A2584.IsTNorm T ↔ Audit.A2584s1.IsTNorm T := by
  simp only [Audit.A2584.IsTNorm, Audit.A2584s1.IsTNorm, in01_iff_mem_Icc]

private lemma genPseudoHomog_iff (T F : ℝ → ℝ → ℝ) :
    Audit.A2584.GenPseudoHomog T F ↔ Audit.A2584s1.GeneralPseudoHomogeneous T F := by
  simp only [Audit.A2584.GenPseudoHomog, Audit.A2584s1.GeneralPseudoHomogeneous,
    Audit.A2584s1.IsBinaryFunction01, isTNorm_iff, in01_iff_mem_Icc]

private lemma case2_iff (T F : ℝ → ℝ → ℝ) :
    (∃ β : ℝ, 0 < β ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (0 < x → 0 < y → T x y = (max (x ^ β + y ^ β - 1) 0) ^ β⁻¹) ∧
        ((x = 0 ∨ y = 0) → T x y = 0)) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (0 < x → 0 < y → F x y = (max (x ^ β + (x * y) ^ β - 1) 0) ^ β⁻¹) ∧
        ((x = 0 ∨ y = 0) → F x y = 0))) ↔
    Audit.A2584s1.Case2 T F := by
  simp only [Audit.A2584s1.Case2, in01_iff_mem_Icc, one_div]
  refine exists_congr fun β => and_congr_right fun _ => and_congr ?_ ?_ <;>
  · refine forall₂_congr fun x y => imp_congr_right fun hx => imp_congr_right fun hy => ?_
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => h1 h.1 h.2.2.1, fun h => h2 ?_⟩
      by_contra hne
      push_neg at hne
      exact h ⟨lt_of_le_of_ne hx0 (Ne.symm hne.1), hx1, lt_of_le_of_ne hy0 (Ne.symm hne.2), hy1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun hpx hpy => h1 ⟨hpx, hx1, hpy, hy1⟩, fun h0 => h2 ?_⟩
      rintro ⟨hpx, _, hpy, _⟩
      rcases h0 with rfl | rfl <;> linarith

private lemma case4_iff (T F : ℝ → ℝ → ℝ) :
    (∃ β : ℝ, β < 0 ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (0 < x → 0 < y → T x y = (x ^ β + y ^ β - 1) ^ β⁻¹) ∧
        ((x = 0 ∨ y = 0) → T x y = 0)) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (0 < x → 0 < y → F x y = (x ^ β + (x * y) ^ β - 1) ^ β⁻¹) ∧
        ((x = 0 ∨ y = 0) → F x y = 0))) ↔
    Audit.A2584s1.Case4 T F := by
  simp only [Audit.A2584s1.Case4, in01_iff_mem_Icc, one_div]
  refine exists_congr fun β => and_congr_right fun _ => and_congr ?_ ?_ <;>
  · refine forall₂_congr fun x y => imp_congr_right fun hx => imp_congr_right fun hy => ?_
    obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp hy
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => h1 h.1 h.2.2.1, fun h => h2 ?_⟩
      by_contra hne
      push_neg at hne
      exact h ⟨lt_of_le_of_ne hx0 (Ne.symm hne.1), hx1, lt_of_le_of_ne hy0 (Ne.symm hne.2), hy1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun hpx hpy => h1 ⟨hpx, hx1, hpy, hy1⟩, fun h0 => h2 ?_⟩
      rintro ⟨hpx, _, hpy, _⟩
      rcases h0 with rfl | rfl <;> linarith

private lemma case5_pair_iff {P₁ P₂ P₃ P₄ B R₁ R₂ : Prop} :
    (((P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ ¬ B) → R₁) ∧ ((¬ (P₁ ∧ P₂ ∧ P₃ ∧ P₄) ∨ B) → R₂)) ↔
    ((((P₁ ∧ P₂ ∧ P₃ ∧ P₄) ∧ ¬ B) → R₁) ∧ (¬ ((P₁ ∧ P₂ ∧ P₃ ∧ P₄) ∧ ¬ B) → R₂)) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩, fun h => h2 ?_⟩
    by_cases hA : P₁ ∧ P₂ ∧ P₃ ∧ P₄
    · right
      by_contra hB
      exact h ⟨hA, hB⟩
    · left
      exact hA
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩, fun h => h2 ?_⟩
    rintro ⟨hA, hB⟩
    rcases h with hnA | hB'
    · exact hnA hA
    · exact hB hB'

private lemma case5_iff (T F : ℝ → ℝ → ℝ) :
    (∃ c ∈ Set.Ioo (0 : ℝ) 1,
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        ((0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
            ¬ (c ≤ x ∧ x < 1 ∧ c ≤ y ∧ y < 1)) → T x y = 0) ∧
        ((¬ (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1) ∨
            (c ≤ x ∧ x < 1 ∧ c ≤ y ∧ y < 1)) → T x y = min x y)) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        ((0 < x ∧ x < 1 ∧ 0 < x * y ∧ x * y < 1 ∧
            ¬ (c ≤ x ∧ x < 1 ∧ c ≤ x * y ∧ x * y < 1)) → F x y = 0) ∧
        ((¬ (0 < x ∧ x < 1 ∧ 0 < x * y ∧ x * y < 1) ∨
            (c ≤ x ∧ x < 1 ∧ c ≤ x * y ∧ x * y < 1)) → F x y = x * y))) ↔
    Audit.A2584s1.Case5 T F := by
  simp only [Audit.A2584s1.Case5, in01_iff_mem_Icc, Set.mem_Ioo]
  refine exists_congr fun c => ⟨fun ⟨⟨hc0, hc1⟩, hT, hF⟩ => ⟨hc0, hc1, ?_, ?_⟩,
      fun ⟨hc0, hc1, hT, hF⟩ => ⟨⟨hc0, hc1⟩, ?_, ?_⟩⟩
  · intro x y hx hy; exact case5_pair_iff.mp (hT x y hx hy)
  · intro x y hx hy; exact case5_pair_iff.mp (hF x y hx hy)
  · intro x y hx hy; exact case5_pair_iff.mpr (hT x y hx hy)
  · intro x y hx hy; exact case5_pair_iff.mpr (hF x y hx hy)

private lemma case6_iff (T F : ℝ → ℝ → ℝ) :
    ((∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (x < 1 ∧ y < 1 → T x y = 0) ∧ (¬ (x < 1 ∧ y < 1) → T x y = min x y)) ∧
      (∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
        (x < 1 → F x y = 0) ∧ (x = 1 → F x y = y))) ↔
    Audit.A2584s1.Case6 T F := by
  simp only [Audit.A2584s1.Case6, in01_iff_mem_Icc]
  refine and_congr ?_ ?_
  · refine forall₂_congr fun x y => imp_congr_right fun hx => imp_congr_right fun hy => ?_
    obtain ⟨hx0, _⟩ := Set.mem_Icc.mp hx
    obtain ⟨hy0, _⟩ := Set.mem_Icc.mp hy
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 ⟨h.2.1, h.2.2.2⟩, fun h => h2 fun hxy => h ⟨hx0, hxy.1, hy0, hxy.2⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 ⟨hx0, h.1, hy0, h.2⟩, fun h => h2 fun hxy => h ⟨hxy.2.1, hxy.2.2.2⟩⟩
  · refine forall₂_congr fun x y => imp_congr_right fun hx => imp_congr_right fun _ => ?_
    obtain ⟨hx0, _⟩ := Set.mem_Icc.mp hx
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 h.2, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 ⟨hx0, h⟩, h2⟩

theorem solution : Audit.A2584.claim_1 ↔ Audit.A2584s1.claim_1 := by
  unfold Audit.A2584.claim_1 Audit.A2584s1.claim_1
  refine forall₂_congr fun T F => iff_congr (genPseudoHomog_iff T F) ?_
  refine or_congr (by simp only [Audit.A2584s1.Case1, in01_iff_mem_Icc]) ?_
  refine or_congr (case2_iff T F) ?_
  refine or_congr (by simp only [Audit.A2584s1.Case3, in01_iff_mem_Icc]) ?_
  refine or_congr (case4_iff T F) ?_
  exact or_congr (case5_iff T F) (case6_iff T F)

end Sub.S2584s1
