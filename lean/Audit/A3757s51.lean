import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3757s51

def claim_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (Δ : ℕ) (d : V → ℕ) (E2 : Finset (V × V)) (V1 : Finset V) (v : V),
    v ∈ V1 →
    (Δ : ℝ) ≠ 0 →
    (d v : ℝ) ≠ 0 →
    (d v : ℝ) ≠ 1 →
    ((E2.filter (fun p : V × V => p.2 = v)).card : ℝ) = (d v : ℝ) - 1 →
    1 / ((Δ : ℝ) * (d v : ℝ)) =
      ∑ p ∈ E2.filter (fun p : V × V => p.2 = v),
        1 / ((Δ : ℝ) * (d v : ℝ) * ((d v : ℝ) - 1))

end Audit.A3757s51
