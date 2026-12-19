import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s27

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (m : ℕ), 0 < m →
    ∃ (C : ℝ), 0 < C ∧
      ∀ (N d k : ℕ), 0 < N → ∀ (S : Finset (Fin N → ZMod 3)),
        S.card = d → k ≤ d →
        Module.finrank (ZMod 3) ↥(Submodule.span (ZMod 3) (S : Set (Fin N → ZMod 3))) = d - k →
        (Nat.card {p : (Fin m → S) × (Fin m → S) //
          ∑ i : Fin m, (p.1 i).val = ∑ i : Fin m, (p.2 i).val} : ℝ) ≤
          C * (k : ℝ) ^ (2 * m)

end Audit.A3490s27
