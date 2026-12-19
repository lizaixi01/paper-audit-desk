import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3520s2

open Polynomial

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (L : ℕ), 0 < L →
    ∀ (hbar : ℂ), hbar ≠ 0 →
      ∀ (Q : Polynomial ℂ), Q.Monic → 0 < Q.natDegree →
        ((∃ T : Polynomial ℂ,
          (X + C (hbar / 2)) ^ L * Q.comp (X + C (-hbar)) +
            (X + C (-(hbar / 2))) ^ L * Q.comp (X + C hbar) = T * Q) ↔
        ((X + C hbar) ^ L * Q.comp (X + C (-(hbar / 2))) +
          (X + C (-hbar)) ^ L * Q.comp (X + C (hbar / 2))) %ₘ Q = 0)

end Audit.A3520s2
