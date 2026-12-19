import Mathlib
import Audit.A4257

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8288

open Audit.A4257

open MeasureTheory
open scoped ENNReal

theorem nearestNeg (x : ℝ) : nearestDist (-x) = nearestDist x := by
  unfold nearestDist
  by_cases he : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr he,he]
  rw [Int.fract_neg he,sub_sub_cancel,min_comm]

theorem nearestAbs (k : ℤ) (x : ℝ) :
    nearestDist ((k.natAbs:ℝ)*x) = nearestDist ((k:ℝ)*x) := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rcases le_total 0 (k:ℝ) with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,neg_mul,nearestNeg]

noncomputable def windowPair (d : ℕ) (δ : ℝ) (j : ℕ) :=
  Set.Icc ((j:ℝ)/d) (((j:ℝ)+δ)/d) ∪
    Set.Icc (((j:ℝ)+1-δ)/d) (((j:ℝ)+1)/d)

theorem pairVolume {d : ℕ} {δ : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ) (j : ℕ) :
    volume (windowPair d δ j) ≤ ENNReal.ofReal (2*δ/d) := by
  apply (measure_union_le _ _).trans
  rw [Real.volume_Icc,Real.volume_Icc,
    show ((j:ℝ)+δ)/d-j/d=δ/d by ring,
    show ((j:ℝ)+1)/d-((j:ℝ)+1-δ)/d=δ/d by ring,
    ← ENNReal.ofReal_add (by positivity) (by positivity),← add_div,← two_mul]

-- On a unit interval the d periods contribute two windows apiece.
-- The right endpoint belongs to the last window as well.
theorem frequencyCover {d : ℕ} {δ x : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (h : nearestDist (d*x) < δ) :
    x ∈ ⋃ j ∈ Finset.range d, windowPair d δ j := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨hx,hx'⟩ := Set.mem_Icc.mp hx
  rcases hx'.eq_or_lt with he|he
  · refine Set.mem_iUnion.mpr ⟨d-1,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),Or.inr ?_⟩⟩
    rw [Set.mem_Icc,Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one,sub_add_cancel,he,
      div_le_iff₀ hd',le_div_iff₀ hd']
    constructor <;> linarith
  let j := ⌊(d:ℝ)*x⌋.toNat
  have hn : 0 ≤ ⌊(d:ℝ)*x⌋ := Int.floor_nonneg.mpr (by positivity)
  have hj : (j:ℤ) = ⌊(d:ℝ)*x⌋ := Int.toNat_of_nonneg hn
  have ht : j<d := by
    have hv : (j:ℤ) < (d:ℤ) := by
      rw [hj,Int.floor_lt,Int.cast_natCast]
      nlinarith
    exact_mod_cast hv
  have hb : Int.fract ((d:ℝ)*x)+j=d*x := by
    rw [show (j:ℝ) = (⌊(d:ℝ)*x⌋:ℝ) by exact_mod_cast hj,Int.fract_add_floor]
  have h₁ := Int.fract_nonneg ((d:ℝ)*x)
  have h₂ := Int.fract_lt_one ((d:ℝ)*x)
  refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr ht,?_⟩⟩
  rcases min_lt_iff.mp h with hl|hr
  · left
    rw [Set.mem_Icc,div_le_iff₀ hd',le_div_iff₀ hd']
    constructor <;> linarith
  right
  rw [Set.mem_Icc,div_le_iff₀ hd',le_div_iff₀ hd']
  constructor <;> linarith

noncomputable def nearEvent (k : ℤ) (δ : ℝ) :=
  {x : ℝ | k ≠ 0 ∧ x ∈ Set.Icc (0:ℝ) 1 ∧ nearestDist ((k:ℝ)*x) < δ}

theorem frequencyVolume (k : ℤ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (nearEvent k δ) ≤ ENNReal.ofReal (2*δ) := by
  by_cases h : k=0
  · simp [h,nearEvent]
  have hd : 0 < k.natAbs := Int.natAbs_pos.mpr h
  have hs : nearEvent k δ ⊆ ⋃ j ∈ Finset.range k.natAbs, windowPair k.natAbs δ j := by
    rintro x ⟨_,hx,hx'⟩
    exact frequencyCover hd hδ hx (by rwa [nearestAbs])
  apply ((measure_mono hs).trans (measure_biUnion_finset_le _ _)).trans
  apply (Finset.sum_le_sum (fun j _ => pairVolume hd hδ j)).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),mul_div_cancel₀ _ (Nat.cast_pos.mpr hd).ne']

theorem prove_claim_6 : Audit.A4257.claim_6 := by
  intro B ε he _
  let D := differenceSet B
  let δ := ε/(D.card:ℝ)
  have hs : {α : ℝ | α ∈ Set.Icc 0 1 ∧ ∃ m ∈ B, ∃ n ∈ B, m ≠ n ∧
      nearestDist (((m-n:ℤ):ℝ)*α) < δ} ⊆ ⋃ k ∈ D, nearEvent k δ := by
    rintro α ⟨ha,m,hm,n,hn,hne,ht⟩
    have hd : m-n ∈ D :=
      Finset.mem_image.mpr ⟨(m,n),Finset.mem_product.mpr ⟨hm,hn⟩,rfl⟩
    exact Set.mem_iUnion.mpr ⟨m-n,Set.mem_iUnion.mpr ⟨hd,sub_ne_zero.mpr hne,ha,ht⟩⟩
  have hδ : 0 ≤ δ := by unfold δ;positivity
  apply ((measure_mono hs).trans (measure_biUnion_finset_le _ _)).trans
  apply (Finset.sum_le_sum (fun k _ => frequencyVolume k hδ)).trans
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  by_cases hd : D.card = 0
  · rw [hd,Nat.cast_zero,zero_mul];positivity
  have hp : (D.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  unfold δ
  exact le_of_eq (by field_simp)

end Sub.S8288
