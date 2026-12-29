import Mathlib
import Audit.A3540
import Audit.A3540s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3540s4

open Audit.A3540
private abbrev V := Fin 1 → ℝ
private def box : Set V := {w | (-1 / 2 : ℝ) ≤ w 0 ∧ w 0 ≤ 1 / 2}
private noncomputable def seg : Set ℝ := Set.Icc (-1 / 2) (1 / 2)
private def vec (x : ℝ) : V := fun _ => x

private theorem dot (u w : V) : u ⬝ᵥ w = u 0 * w 0 := by
  simp [dotProduct]

private theorem range_eq (u : V) :
    (fun w => u ⬝ᵥ w) '' box = (fun x => u 0 * x) '' seg := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w 0,hw,(dot u w).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨vec x,hx,dot u _⟩

private theorem optimal (u w : V) : w ∈ optSolSet box u ↔
    w 0 ∈ Audit.A3540s4.WStar seg (u 0) := by
  have hb : BddBelow ((fun x => u 0 * x) '' seg) :=
    (isCompact_Icc.image (continuous_const.mul continuous_id)).bddBelow
  constructor
  · rintro ⟨hw,h⟩
    refine ⟨hw,le_antisymm (le_csInf ⟨_,w 0,hw,rfl⟩ ?_) (csInf_le hb ⟨w 0, hw, rfl⟩)⟩
    rintro _ ⟨x,hx,rfl⟩
    simpa only [dot,vec] using h (vec x) hx
  · rintro ⟨hw,h⟩
    refine ⟨hw,fun v hv => ?_⟩
    rw [dot,dot]
    exact h.le.trans (csInf_le hb ⟨v 0,hv,rfl⟩)

private theorem sameLoss (f : V → V) (x y : ℝ) :
    spoPlusLoss box f (vec x) (vec y) =
    Audit.A3540s4.spoPlusLoss seg (fun t => f (vec t) 0) x y := by
  unfold spoPlusLoss supportFun optVal Audit.A3540s4.spoPlusLoss
    Audit.A3540s4.suppS Audit.A3540s4.zStar
  rw [range_eq,range_eq,dot]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vec, mul_assoc]

theorem solution : Audit.A3540.claim_4 ↔ Audit.A3540s4.claim_1 := by
  constructor
  · intro h g hg x y hy
    let f : V → V := fun u => vec (g (u 0))
    have hf : isOracle box f := fun u => (optimal u _).mpr (hg (u 0))
    exact (sameLoss f x y).symm.trans (h f hf x y hy)
  · intro h f hf x y hy
    have hw := fun t => (optimal (vec t) _).mp (hf (vec t))
    exact (sameLoss f x y).trans (h (fun t => f (vec t) 0) hw x y hy)

end Sub.S3540s4
