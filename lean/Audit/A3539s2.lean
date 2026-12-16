import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3539s2

def ThreeSparseOver {F : Type*} [Field F] (f : Polynomial F) : Prop :=
  ∀ g : Polynomial F, Irreducible g → g ∣ f →
    g.support.card = 2 ∨ g.support.card = 3

def claim_1 : Prop :=
  ∀ q : ℕ, Odd q → (∃ r k : ℕ, r.Prime ∧ 0 < k ∧ q = r ^ k) →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
      {p : ℕ | p.Prime ∧ ThreeSparseOver (Polynomial.X ^ p - 1 : Polynomial F)}.Finite

end Audit.A3539s2
