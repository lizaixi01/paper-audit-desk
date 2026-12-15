import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s86

noncomputable def N (F : Type) [Field F] [Fintype F] (k : ℕ) (b : F) (D : Finset F) : ℕ :=
  (@Finset.filter (Finset F) (fun s => s.card = k ∧ Finset.sum s (fun x => x) = b)
    (Classical.decPred _) D.powerset).card

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (q n k : ℕ) (D : Finset F),
    Fintype.card F = q →
    D.card = n →
    0 < n →
    q ≥ n →
    n ≥ q - 1 →
    q > 5 →
    1 ≤ k →
    k ≤ n →
    2 < k →
    k < q - 3 →
    ∀ b : F, N F (k + 1) b D > 0

end Audit.A3348s86
