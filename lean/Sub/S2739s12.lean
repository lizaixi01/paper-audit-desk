import Mathlib
import Audit.A2739
import Audit.A2739s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2739s12

open scoped NNReal ENNReal
open MeasureTheory
open Audit.A2739
open Audit.A2739s12

private theorem cond {K : Type} [RCLike K] (a A : K) (f g : ℕ → K) (t : ℕ) :
    auditCond a A f g t =
      RCLike.re ((A * g t - f t) * (star (f t) - star a * star (g t))) := by
  simp [auditCond, RCLike.star_def]

private theorem cross {K : Type} [RCLike K] (w : ℝ) (f g : ℕ → K) (t : ℕ) :
    w • auditCross f g t = algebraMap ℝ K w * f t * star (g t) := by
  rw [Algebra.smul_def]
  simp only [auditCross, RCLike.star_def, mul_assoc]

theorem solution : Audit.A2739.claim_12 ↔ Audit.A2739s12.claim_1 := by
  constructor
  · rintro ⟨bound, best⟩
    constructor
    · intro K inst w hw a A x y hx hy h
      let u : ℕ → ℝ≥0 := fun i => ⟨w i,hw i⟩
      have hu : ∀ i, (u i : ℝ) = w i := fun _ => rfl
      have res := bound K u a A x y hx hy (by simpa only [cond,hu] using h)
      simpa only [auditNumericBounds,auditNormSq,cross,hu] using res
    · intro C hyp
      apply best C
      intro K inst u a A x y hx hy h
      refine ⟨(bound K u a A x y hx hy h).1, ?_⟩
      simp only [auditNormSq, cross]
      apply hyp K (fun i => (u i : ℝ)) (fun i => (u i).property) a A x y hx hy
      simpa only [cond] using h
  · rintro ⟨bound, best⟩
    constructor
    · intro K inst u a A x y hx hy h
      simp only [auditNumericBounds, auditNormSq, cross]
      exact bound K (fun i => (u i : ℝ)) (fun i => (u i).property) a A x y hx hy
        (by simpa only [cond] using h)
    · intro C hyp
      apply best C
      intro K inst w hw a A x y hx hy h
      let u : ℕ → ℝ≥0 := fun i => ⟨w i,hw i⟩
      have hu : ∀ i, (u i : ℝ) = w i := fun _ => rfl
      have res := hyp K u a A x y hx hy (by simpa only [cond,hu] using h)
      simpa only [auditNormSq,cross,hu] using res.2

end Sub.S2739s12
