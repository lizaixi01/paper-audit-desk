import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s10

def prismVertex (k : ℕ) := Fin (6 * k + 1) × Bool

def cycleAdj {k : ℕ} (a b : Fin (6 * k + 1)) : Prop :=
  b = a + 1 ∨ a = b + 1

def prismAdj {k : ℕ} (p q : prismVertex k) : Prop :=
  (p.1 = q.1 ∧ p.2 ≠ q.2) ∨
  (p.2 = q.2 ∧ cycleAdj p.1 q.1)

def labelU (k : ℕ) (j : ℕ) : prismVertex k :=
  (⟨(j - 1) % (6 * k + 1), Nat.mod_lt _ (by omega)⟩, false)

def labelV (k : ℕ) (j : ℕ) : prismVertex k :=
  (⟨(j - 1) % (6 * k + 1), Nat.mod_lt _ (by omega)⟩, true)

def printedWitness (k : ℕ) : Set (prismVertex k) :=
  (⋃ i ∈ Finset.range k,
    {labelU k (6 * i + 1), labelU k (6 * i + 2),
     labelV k (6 * k + 4), labelV k (6 * k + 5)}) ∪
  {labelU k (6 * k + 1)}

def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∀ v : prismVertex k, ∃ s ∈ printedWitness k, prismAdj v s) ∧
    (printedWitness k).ncard = 4 * k + 1

end Audit.A3461s10
