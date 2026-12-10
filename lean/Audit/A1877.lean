import Mathlib.Data.Int.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Audit.A1877

def binaryPairs : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

def pieceQuadratic (marked : Bool) (p : Bool × Bool) : Bool :=
  Bool.xor (p.1 && p.2) (marked && Bool.xor p.1 p.2)

def pieceCubic (p : Bool × Bool) : Bool := p.1 && p.2 && Bool.xor p.1 p.2

def parityCounts : List Bool → Int × Int
  | [] => (1,0)
  | m::ms =>
    let (z,o) := parityCounts ms
    let cubicZeros := binaryPairs.filter (fun p => !(pieceCubic p))
    let a : Int := (cubicZeros.filter (fun p => !(pieceQuadratic m p))).length
    let b : Int := (cubicZeros.filter (pieceQuadratic m)).length
    (a*z+b*o,a*o+b*z)

def claim_1 : Prop :=
  ∀ (r k : Nat), 0 < r → k ≤ r →
    let terms := List.replicate k true ++ List.replicate (r-k) false
    let qPower := (2:Int)^r
    let sign := (-1:Int)^k
    4*(parityCounts terms).1 = qPower*(qPower+sign*(2+qPower*sign))

end Audit.A1877
