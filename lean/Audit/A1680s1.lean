import Mathlib

set_option autoImplicit false

namespace Audit.A1680s1

def gchoose (n k : Int) : Int :=
  if k < 0 ∨ n < k then 0 else (Nat.choose (Int.toNat n) (Int.toNat k) : Int)
def F (a b : Nat) (c : Int) (t : Nat) : Int :=
  Finset.sum (Finset.range (a + b + 1)) (fun j =>
    (-1) ^ j * gchoose ((a : Int) + (b : Int)) (j : Int) *
      gchoose (((t : Int) + 1) * ((b : Int) - (j : Int)) + (a : Int) + c - 1)
        ((a : Int) + (b : Int) - 1))
def claim_1 : Prop :=
  ∀ a b t : Nat,
    F (a + 1) b 0 t =
      Finset.sum (Finset.range (t + 1)) (fun i => F a b (-(i : Int)) t)

end Audit.A1680s1
