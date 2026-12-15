import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2888s4

def BuyerAction := Option (ℝ × Set ℕ)

def BuyerProfile (n : ℕ) := Fin n → BuyerAction

def BidIndependent {n : ℕ} (A : Set (BuyerProfile n))
    (p : BuyerProfile n → ℝ) (i : Fin n) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A,
    (∀ j, j ≠ i → a j = b j) →
    (a i).map Prod.snd = (b i).map Prod.snd →
    p a = p b

def claim_1 : Prop :=
  ∀ (n : ℕ) (s : Fin n) (A : Set (BuyerProfile n))
    (p : BuyerProfile n → ℝ),
    ∀ i : Fin n, i ≠ s → BidIndependent A p i

end Audit.A2888s4
