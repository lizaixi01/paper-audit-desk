import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3828s19

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (d d_out : ℕ), 0 < d → 0 < d_out →
    ∀ (N : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d_out) (Fin d_out) ℂ),
      (∃ (m : ℕ) (E : Fin m → Matrix (Fin d_out) (Fin d) ℂ),
        (∑ i : Fin m, (E i).conjTranspose * E i) = 1 ∧
        ∀ σ, N σ = ∑ i : Fin m, E i * σ * (E i).conjTranspose) →
      ∃ (c : ℕ) (A : Fin c → Matrix (Fin d_out) (Fin d) ℂ),
        c ≤ d ^ 2 ∧
        (∑ k : Fin c, (A k).conjTranspose * A k) = 1 ∧
        ∀ σ, N σ = ∑ k : Fin c, A k * σ * (A k).conjTranspose

end Audit.A3828s19
