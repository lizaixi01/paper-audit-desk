import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s9

def claim_1 : Prop :=
  ∀ (n k d r q : ℕ) (F : Type) [Field F] [Fintype F] (hc : Fintype.card F = q),
    2 < d → d < r + 3 → r ∣ k → n = k + k / r + (d - 2) →
    ¬ ∃ c : Fin n → (Fin k → F),
      (Submodule.span F (Set.range c) = ⊤) ∧
      (∀ S : Finset (Fin n),
        Submodule.span F ((c '' S : Set (Fin k → F))) ≠ ⊤ →
        S.card ≤ n - d) ∧
      (∀ i : Fin n, ∃ (R : Finset (Fin n)) (lam : Fin n → F),
        R.card ≤ r ∧ c i = ∑ j ∈ R, lam j • c j)

end Audit.A3748s9
