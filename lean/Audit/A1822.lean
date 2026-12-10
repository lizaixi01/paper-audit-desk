import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

namespace Audit.A1822

abbrev Pair := Int×Int

def add (a b : Pair) : Pair := (a.1+b.1,a.2+b.2)
def scale (k : Int) (a : Pair) : Pair := (k*a.1,k*a.2)
def mul (a b : Pair) : Pair :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1-a.2*b.2)

def terms (q qi : Pair) (x : Int) : Nat → List Pair
  | 0 => [(0,0)]
  | n+1 =>
    let prev := terms q qi x n
    let s := prev.zipIdx.foldl (fun acc (b,j) =>
      add acc (scale (Int.ofNat (Nat.choose (n+1) j) * 3^(n-j)) b)) (0,0)
    let base := (3^n*(Int.ofNat (n+1))*x^n,0)
    prev ++ [mul (add qi (-1,0)) (add base (scale (-1) (mul q s)))]

def check (x : Int) : Bool :=
  let q : Pair := (0,1)
  let qi : Pair := (-1,-1)
  let a := terms q qi (1-x) 9
  let b := terms qi q x 9
  (List.range 10).all (fun n => mul q a[n]! == scale ((-1:Int)^n) b[n]!)

def claim_1 : Prop := ∀ i : Fin 6, check ((i.val : Int)-2) = true

end Audit.A1822
