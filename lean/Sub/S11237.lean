import Audit.A11188
import Audit.A11188s4
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11237

open Finset

theorem shift170 (f : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range k, f (i + 1)) = ∑ i ∈ Icc 1 k, f i := by
  refine sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  · intro i _ j _ h
    exact Nat.succ.inj h
  · intro j hj
    rw [mem_Icc] at hj
    exact ⟨j - 1, mem_range.mpr (by omega), by omega⟩
  · intro i _
    rfl

theorem half170 (w : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range k, w (i+1)) / 2 = 1 / 2 * ∑ i ∈ Icc 1 k, w i := by
  rw [shift170]
  ring

theorem solution : Audit.A11188.claim_4 ↔ Audit.A11188s4.claim_1 := by
  constructor
  · intro H u S w hu hm h₀ hw hr k hk
    have r (i : ℕ) (hi : 1 ≤ i) :
        u i ^ 2 ≤ S i + ∑ j ∈ range i, w (j+1)*u (j+1) := by
      rw [shift170 (fun a => w a * u a)]
      exact hr i hi
    simpa only [half170] using H u S w hu hm h₀ hw r k hk
  · intro H u S w hu hm h₀ hw hr k hk
    have r (i : ℕ) (hi : 1 ≤ i) :
        u i ^ 2 ≤ S i + ∑ j ∈ Icc 1 i, w j*u j := by
      rw [← shift170 (fun a => w a * u a)]
      exact hr i hi
    simpa only [half170] using H u S w hu hm h₀ hw r k hk

end Sub.S11237
