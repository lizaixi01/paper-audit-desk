import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

namespace Audit.A1891

def claim_1 : Prop :=
  ∀ (n q r lam i : Nat) (D : Finset (Finset (Fin n))),
    r ≤ q → q ≤ n → i < r →
    (∀ block ∈ D, block.card = q) →
    (∀ R : Finset (Fin n), R.card = r → (D.filter (R ⊆ ·)).card = lam) →
    Nat.choose (q-i) (r-i) ∣ lam*Nat.choose (n-i) (r-i)

end Audit.A1891
