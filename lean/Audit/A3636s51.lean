import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s51

def kron {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin p) (Fin q) ℂ) :
    Matrix (Fin m × Fin p) (Fin n × Fin q) ℂ := Matrix.kroneckerMap (fun x y => x * y) A B

def claim_1 : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ),
    (∃ (P : Matrix (Fin m) (Fin m) ℂ) (d : Fin m → ℂ),
        IsUnit P ∧ P⁻¹ * A * P = Matrix.diagonal d) →
    (∃ (Q : Matrix (Fin n) (Fin n) ℂ) (g : Fin n → ℂ),
        IsUnit Q ∧ Q⁻¹ * B * Q = Matrix.diagonal g) →
    (∀ (a b c e : ℕ),
        kron (A ^ a) (B ^ b) * kron (A ^ c) (B ^ e) =
          kron (A ^ c) (B ^ e) * kron (A ^ a) (B ^ b))
    ∧ ∃ (S : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ), IsUnit S ∧
        ∀ (a b : ℕ), ∃ (f : Fin m × Fin n → ℂ),
          S⁻¹ * kron (A ^ a) (B ^ b) * S = Matrix.diagonal f

end Audit.A3636s51
