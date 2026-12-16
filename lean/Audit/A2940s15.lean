import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2940s15

def flipC (b : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | 0, _ + 1 => false
  | i + 1, j + 1 => ((flipC b i j) && b (i + 1)) || (flipC b i (j + 1))

def countOnes (b : Nat → Bool) (n : Nat) : Nat :=
  ((Finset.range n).filter (fun i => b (i + 1))).card

def aAux (b : Nat → Bool) (n : Nat) (i : Nat) : Bool :=
  decide (i ≤ countOnes b n)

def claim_1 : Prop :=
  ∀ (b : Nat → Bool) (n : Nat), 0 < n →
    ∀ i : Nat, 1 ≤ i → i ≤ n → aAux b n i = flipC b i n

end Audit.A2940s15
