import Mathlib
import Audit.A2515
import Audit.A2515s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2515s6

open scoped BigOperators

theorem solution : Audit.A2515.claim_6 ↔ Audit.A2515s6.claim_1 := by
  unfold Audit.A2515.claim_6 Audit.A2515s6.claim_1
  have eqP (u : ℂ) (N n : ℕ) : Audit.A2515.rawProduct u N n = Audit.A2515s6.coeffProduct u N n := by
    induction N generalizing n with
    | zero => rfl
    | succ N ih => simp only [Audit.A2515.rawProduct, Audit.A2515s6.coeffProduct, ih]; rfl
  have eqR (k n : ℕ) : Audit.A2515.parts k n = Audit.A2515s6.reciprocalComps k n := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih => simp only [Audit.A2515.parts, Audit.A2515s6.reciprocalComps, ih]
  constructor
  · intro h u x N n h1 h0 hN
    simpa only [Audit.A2515.polyH, Audit.A2515s6.higher, Audit.A2515.weighted, eqP, eqR, Audit.A2515.H, Audit.A2515s6.he] using h u h1 h0 N hN n x
  · intro h u h1 h0 N hN n x
    simpa only [Audit.A2515.polyH, Audit.A2515s6.higher, Audit.A2515.weighted, eqP, eqR, Audit.A2515.H, Audit.A2515s6.he] using h u x N n h1 h0 hN

end Sub.S2515s6
