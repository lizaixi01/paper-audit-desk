import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2887s7

def claim_1 : Prop :=
  ∀ (d : ℕ) (lam : Fin d → ℕ)
    (V : Type*) [AddCommGroup V] [Module ℝ V]
    (p : V →ₗ[ℝ] V) (f₀ : V),
    p f₀ = (∏ i : Fin d, ((lam i).factorial : ℝ)) • f₀

end Audit.A2887s7
