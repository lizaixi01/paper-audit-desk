import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3913s15

def flipBits {n : ℕ} (w : Fin n → Bool) (S : Finset ℕ) : Fin n → Bool :=
  fun j => if j.1 + 1 ∈ S then !w j else w j

def bitVal (x : Bool) : ℕ :=
  if x then 1 else 0

def dpEntry (b : ℕ → Bool) (i j : ℕ) : Bool :=
  decide (j ≤ ((Finset.Icc (1 : ℕ) i).filter (fun k => b k = true)).card)

def claim_1 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (w : Fin n → Bool) (a : ℕ → Bool),
    let b : ℕ → Bool := fun i => f (flipBits w {i})
    Finset.sum (Finset.Icc (1 : ℕ) n) (fun i => bitVal (a i)) =
      Finset.sum (Finset.Icc (1 : ℕ) n) (fun i => bitVal (b i)) →
    (∀ i : ℕ, 1 ≤ i → i < n → bitVal (a (i + 1)) ≤ bitVal (a i)) →
    ∀ i : ℕ, 1 ≤ i → i ≤ n → a i = dpEntry b i n

end Audit.A3913s15
