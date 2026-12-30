import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11306s1

noncomputable def sheekeyValue {E : Type} [Field E] {k : ℕ} (q h : ℕ) (hk : 0 < k)
    (η : E) (a : Fin k → E) (x : E) : E :=
  (∑ i : Fin k, a i * x ^ (q ^ i.val)) +
    η * (a ⟨0,hk⟩) ^ (q^h) * x ^ (q^k)

def claim_1 : Prop :=
  ∀ (F E : Type) [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (n k h : ℕ) (hk : 0 < k), k < n → Module.finrank F E = n →
    let q := Fintype.card F
    ∀ η : E, η ^ ((q^n-1)/(q-1)) ≠ (-1:E) ^ (n*k) →
    ∃ S : Submodule F (E →ₗ[F] E),
      (∀ a : Fin k → E, ∃ f ∈ S, ∀ x, f x = sheekeyValue q h hk η a x) ∧
      (∀ f ∈ S, ∃ a : Fin k → E, ∀ x, f x = sheekeyValue q h hk η a x) ∧
      Module.finrank F S = n*k ∧ Nat.card S = q^(n*k) ∧
      IsLeast {d : ℕ | ∃ f ∈ S, ∃ g ∈ S, f ≠ g ∧
        Module.finrank F (LinearMap.range (f-g)) = d} (n-k+1)

end Audit.A11306s1
