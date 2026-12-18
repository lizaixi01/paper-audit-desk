import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s48

open Finset

def rTerm (q p j : ℕ) : ℤ :=
  -(-1 : ℤ) ^ (j / p) * ((q / p - 1).choose (j / p) : ℤ)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F] (p : ℕ) [CharP F p],
    p < (Fintype.card F) → ∀ (k : ℕ) (b : F), 1 ≤ k → 2 * k ≤ (Fintype.card F) - 2 →
      (∑ j ∈ range (k + 1), rTerm (Fintype.card F) p j) ≤
        (((Fintype.card F) : ℤ) - p) * (((Fintype.card F) / p - 1).choose (k / p) : ℤ) +
          ((Fintype.card F) : ℤ) * ∑ j ∈ (range (k + 1)).filter (fun j : ℕ => (j : F) = b), rTerm (Fintype.card F) p j

end Audit.A3269s48
