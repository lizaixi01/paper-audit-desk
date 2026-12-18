import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6506

/-- A family of vectors over ZMod D with no k-sunflower in the all-equal-or-all-different coordinate sense. -/
def SunflowerFreeZD {D n : Nat} (k : Nat) (A : Finset (Fin n → ZMod D)) : Prop :=
  ∀ t : Fin k → (Fin n → ZMod D), (∀ i, t i ∈ A) → Function.Injective t →
    ¬ ∀ i, (∀ j l, t j i = t l i) ∨ (∀ j l, j ≠ l → t j i ≠ t l i)

/-- Conjecture 4: the sunflower conjecture over ZMod D. The printed text says
`Let k ≤ D, and let A ⊂ (Z/DZ)^n be a k-sunflower-free set. Then |A| ≤ b_k^n
for a constant b_k depending only on k.` Hence b is chosen before D. -/
def claim_5 : Prop :=
  ∀ k : Nat, ∃ b : ℝ, 0 < b ∧
    ∀ (D : Nat), k ≤ D →
      ∀ (n : Nat) (A : Finset (Fin n → ZMod D)), SunflowerFreeZD k A →
        (A.card : ℝ) ≤ b ^ n

end Audit.A6506
