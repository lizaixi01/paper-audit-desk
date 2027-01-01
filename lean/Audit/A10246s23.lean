import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s23

def claim_1 : Prop :=
  ∀ (S A : Type) (m : ℕ)
    (C_i : Fin m → S × A × S → ℝ)
    (Δ_i : Fin m → S × A × S → NNReal),
    let C_i_plus : Fin m → S × A × S → ℝ :=
      fun i p => C_i i p + (Δ_i i p : ℝ)
    ∀ (i : Fin m) (s : S) (a : A) (s' : S),
      C_i_plus i (s, a, s') = C_i i (s, a, s') + (Δ_i i (s, a, s') : ℝ)

end Audit.A10246s23
