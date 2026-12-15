import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s9

def PrimePower (q : Nat) : Prop :=
  ∃ p e : Nat, Nat.Prime p ∧ 0 < e ∧ q = p ^ e

def claim_1 : Prop :=
  ∀ (k n d r q : ℕ) (F : Type*) [Field F] [Fintype F] [DecidableEq F],
    PrimePower q →
    Fintype.card F = q →
    2 < d →
    d < r + 3 →
    r ∣ k →
    n = k + k / r + d - 2 →
    ¬∃ (points : Fin n → (Fin k → F)),
      (∀ (S : Finset (Fin n)),
        Submodule.span F (↑(S.image points) : Set (Fin k → F)) ≠ ⊤ →
        S.card ≤ n - d) ∧
      (∀ (i : Fin n), ∃ (R : Finset (Fin n)),
        i ∉ R ∧ R.card ≤ r ∧ points i ∈ Submodule.span F (↑(R.image points) : Set (Fin k → F)))

end Audit.A3759s9
