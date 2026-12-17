import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4068s7

def kSubsets (n k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powersetCard k

def isCrossIntersecting (F G : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ G, (A ∩ B).Nonempty

noncomputable def realChoose (x : ℝ) (m : ℕ) : ℝ :=
  (∏ i ∈ Finset.range m, (x - (i : ℝ))) / (Nat.factorial m : ℝ)

def claim_1 : Prop :=
  ∀ (n a b : ℕ), a + b < n → b < a →
    ∀ (F G : Finset (Finset ℕ)),
      F ⊆ kSubsets n a →
      G ⊆ kSubsets n b →
      isCrossIntersecting F G →
      ∀ (α : ℝ), (a : ℝ) - (b : ℝ) + 1 ≤ α →
        realChoose ((n : ℝ) - α) (n - a) ≤ (F.card : ℝ) →
        (F.card : ℝ) ≤ (Nat.choose (n - a + b - 1) (n - a) : ℝ) →
        (F.card : ℝ) + (G.card : ℝ) ≤
          (Nat.choose n b : ℝ) + realChoose ((n : ℝ) - α) (n - a) - realChoose ((n : ℝ) - α) b

end Audit.A4068s7
