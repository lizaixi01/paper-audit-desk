import Mathlib
import Audit.A10265
import Audit.A10265s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s22

open Audit.A10265 Audit.A10265s22

theorem solution : Audit.A10265.claim_22 ↔ Audit.A10265s22.claim_1 := by
  constructor
  · intro h n m k p X Y s r u _ _ _ _ _ _ hr hu hus
    let τ := learningTimeScale r
    have hτ : 0 < τ := one_div_pos.mpr hr
    obtain ⟨init, sol, mono, lim⟩ := h τ s u hτ hu hus
    refine ⟨init, fun t ht => (sol t ht).2.2, ?_, ?_, lim⟩
    · intro t ht
      exact ⟨(sol t ht).1, (sol t ht).2.1⟩
    · intro t v ht htv
      exact mono ht (le_trans ht htv.le) htv
  · intro h τ s u hτ hu hus
    let X : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
    let Y : Fin 1 → Fin 1 → ℝ := fun _ _ => s
    have hX : ∀ i j : Fin 1, inputCorrelation 1 1 X i j =
        if i = j then (1 : ℝ) else 0 := by
      intro i j
      simp [inputCorrelation, X, Subsingleton.elim i j]
    have eig : IsPositiveSingularValue (inputOutputCorrelation 1 1 1 X Y) s := by
      refine ⟨hu.trans hus, fun _ => 1, fun _ => 1, ?_, ?_, ?_, ?_⟩ <;>
        simp [inputOutputCorrelation, X, Y]
    have step := h 1 1 1 1 X Y s τ⁻¹ u (by decide) (by decide) (by decide) (by decide)
      hX eig (inv_pos.mpr hτ) hu hus
    simp only [learningTimeScale, one_div, inv_inv] at step
    obtain ⟨init, sol, bounds, mono, lim⟩ := step
    refine ⟨init, ?_, ?_, lim⟩
    · intro t ht
      exact ⟨(bounds t ht).1, (bounds t ht).2, sol t ht⟩
    · intro x hx y _ hxy
      exact mono x y hx hxy

end Sub.S10265s22
