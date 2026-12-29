import Mathlib
import Audit.A2887
import Audit.A2887s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2887s5

theorem solution : Audit.A2887.claim_5 ↔ Audit.A2887s5.claim_1 := by
  constructor
  · intro h H K _ _ _ _ _ _ _ hinf A hA
    obtain ⟨⟨R,iso,orth⟩,unit⟩ := h H K hinf A (fun x => (hA x).2)
    let B : H →ₗᵢ[ℂ] K :=
      ⟨(A + R).toLinearMap,iso.norm_map_of_map_zero (map_zero (A + R))⟩
    exact ⟨R, B.inner_map_map, orth, unit R iso orth⟩
  · intro h H K _ _ _ _ _ _ hinf A hA
    have : CompleteSpace H := FiniteDimensional.complete ℂ H
    have hc : Audit.A2887s5.IsContraction A := by
      intro x
      refine ⟨?_,hA x⟩
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
      change RCLike.re (inner ℂ (A x) (A x)) ≤ RCLike.re (inner ℂ x x)
      rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hA x) _
    obtain ⟨R,ip,orth,_⟩ := h H K hinf A hc
    refine ⟨⟨R, ((A+R).toLinearMap.isometryOfInner ip).isometry, orth⟩,?_⟩
    intro S iso orthS x hx
    have u : ‖A x + S x‖ = 1 := (iso.norm_map_of_map_zero (map_zero (A+S)) x).trans hx
    have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (A x) (S x) (orthS x x)
    rw [u] at e
    nlinarith

end Sub.S2887s5
