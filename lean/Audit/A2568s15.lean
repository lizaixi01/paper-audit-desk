import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2568s15

def claim_1 : Prop :=
  ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
    IsUnit A.det →
    ∀ t : ℂ,
      HasDerivAt (fun s : ℂ => (A + s • B).det) (A.det * (A⁻¹ * B).trace) t

end Audit.A2568s15
