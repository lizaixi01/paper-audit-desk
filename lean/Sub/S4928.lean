import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Audit.A4888
import Audit.A4888s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4928

open MeasureTheory

theorem halves {n : ℕ} {U : Set (Fin n → ℝ)} (hu : IsOpen U)
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (b : ℝ)
    (hz : volume {x | f x = b} = 0)
    (he : volume (U ∩ {x | f x < b}) = volume (U ∩ {x | b < f x})) :
    volume (U ∩ {x | f x < b}) = volume U / 2 ∧
    volume (U ∩ {x | b < f x}) = volume U / 2 := by
  let X := U ∩ {x | f x < b}
  let Y := U ∩ {x | b < f x}
  have hd : Disjoint X Y :=
    Set.disjoint_left.mpr fun x hx hy => lt_asymm (show f x < b from hx.2) (show b < f x from hy.2)
  have hm : MeasurableSet Y := hu.measurableSet.inter
    (isOpen_lt continuous_const hf).measurableSet
  have ha : volume U = volume (X ∪ Y) := by
    apply measure_congr
    filter_upwards [show ∀ᵐ x ∂volume, f x ≠ b by simpa only [ae_iff, not_not] using hz] with x hx
    simp only [X, Y, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact or_iff_not_imp_left.mpr fun hn => ⟨h, hx.lt_or_gt.resolve_left (fun l => hn ⟨h,l⟩)⟩
    · exact fun h => h.elim And.left And.left
  change volume X = volume Y at he
  rw [measure_union hd hm, he, ← two_mul] at ha
  change volume X = volume U / 2 ∧ volume Y = volume U / 2
  rw [he, ha, mul_div_assoc, ENNReal.mul_div_cancel (by simp) (by simp)]
  exact ⟨rfl, rfl⟩

theorem hyperplane_null {n : ℕ} (w : Fin n → ℝ) (hw : w ≠ 0) (b : ℝ) :
    volume {x : Fin n → ℝ | (∑ j, w j * x j) = b} = 0 := by
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    ∑ j, w j • LinearMap.proj j
  have hf (x : Fin n → ℝ) : f x = ∑ j, w j * x j := by
    simp [f, LinearMap.sum_apply]
  let H : AffineSubspace ℝ (Fin n → ℝ) :=
    { carrier := {x | f x = b}
      smul_vsub_vadd_mem' := by
        intro c x y z hx hy hz
        change f x = b at hx
        change f y = b at hy
        change f z = b at hz
        change f (c • (x - y) + z) = b
        simp [hx, hy, hz] }
  simp_rw [← hf]
  apply Measure.addHaar_affineSubspace volume H
  intro ht
  have allx (x : Fin n → ℝ) : f x = b := show x ∈ H from ht.symm ▸ AffineSubspace.mem_top ℝ _ x
  have hb : b = 0 := (allx 0).symm.trans (map_zero f)
  apply hw
  ext i
  simpa [hf, hb, Pi.single_apply] using allx (Pi.single i 1)

theorem solution : Audit.A4888.claim_5 ↔ Audit.A4888s5.claim_1 := by
  constructor
  · intro h n hn U hu hv
    obtain ⟨w,b,hw,he⟩ := h n hn U hu hv
    refine ⟨w,b,hw,fun i => halves (hu i) (fun x => ∑ j, w j * x j)
      ?_ b (hyperplane_null w hw b) (he i)⟩
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  · intro h n hn U hu hv
    obtain ⟨w,b,hw,he⟩ := h n hn U hu hv
    exact ⟨w,b,hw, fun i => (he i).1.trans (he i).2.symm⟩

end Sub.S4928
