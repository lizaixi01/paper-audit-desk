import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s9

def claim_1 : Prop :=
  ∀ (q : Type) [Field q] [Fintype q] (n k r d : ℕ),
    2 < d → d < r + 3 → r ∣ k →
    n = k + k / r + d - 2 →
    ¬ ∃ (C : Fin n → (Fin k → q)),
      Module.finrank q (Submodule.span q (Set.range C)) = k ∧
      (∀ S : Finset (Fin n),
        Module.finrank q (Submodule.span q (C '' (S : Set (Fin n)))) ≤ k - 1 →
        S.card ≤ n - d) ∧
      ∀ i : Fin n,
        ∃ S : Finset (Fin n),
          i ∈ S ∧ S.card ≤ r + 1 ∧
          ∃ lam : Fin n → q,
            (∀ j ∈ S, lam j ≠ 0) ∧
            ∑ j ∈ S, lam j • C j = 0

end Audit.A3748s9
