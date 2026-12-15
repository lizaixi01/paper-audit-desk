import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s19

open Complex in
def claim_1 : Prop :=
  ∀ (d d_out : ℕ) (N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d_out) (Fin d_out) ℂ),
  (∀ (σ : Matrix (Fin d) (Fin d) ℂ), (N σ).trace = σ.trace) →
  ∃ (c : ℕ) (A : Fin c → Matrix (Fin d_out) (Fin d) ℂ),
    c ≤ d^2 ∧
    (∀ (σ : Matrix (Fin d) (Fin d) ℂ), N σ = ∑ k : Fin c, A k * σ * (A k).conjTranspose) ∧
    (∑ k : Fin c, (A k).conjTranspose * A k = 1)

end Audit.A3828s19
