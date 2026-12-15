import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s1

noncomputable def subspaceDist {K : Type} [Field K] {n : ℕ}
    (X Y : Submodule K (Fin n → K)) : ℤ :=
  (Module.finrank K ↥(X ⊔ Y) : ℤ) - (Module.finrank K ↥(X ⊓ Y) : ℤ)

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K],
    (∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ Fintype.card K = p ^ k) →
    ∀ (n : ℕ), 0 < n →
    ∀ X Y : Submodule K (Fin n → K),
      (Module.finrank K ↥(X ⊔ Y) : ℤ) =
        (Module.finrank K ↥X : ℤ) +
        (Module.finrank K ↥Y : ℤ) -
        (Module.finrank K ↥(X ⊓ Y) : ℤ) ∧
      subspaceDist X Y =
        (Module.finrank K ↥(X ⊔ Y) : ℤ) -
        (Module.finrank K ↥(X ⊓ Y) : ℤ) ∧
      subspaceDist X Y =
        (Module.finrank K ↥X : ℤ) +
        (Module.finrank K ↥Y : ℤ) -
        2 * (Module.finrank K ↥(X ⊓ Y) : ℤ)

end Audit.A3914s1
