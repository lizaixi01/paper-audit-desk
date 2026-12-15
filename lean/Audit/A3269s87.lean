import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s87

def claim_1 : Prop :=
  ∀ c : ℕ, ∃ Q : ℕ, ∀ (F : Type*) [Field F] [Fintype F],
    Q ≤ Fintype.card F →
    ∀ (D : Finset F), D.card = Fintype.card F - c →
    ∀ (k : ℕ) (u : Polynomial F) (b : F),
      2 < k →
      k < Fintype.card F - 3 →
      u.natDegree = k + 1 →
      ∃ s : Finset F,
        s ∈ D.powersetCard (k + 1) ∧ s.sum (fun x : F => x) = b

end Audit.A3269s87
