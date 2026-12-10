import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Audit.A1837

abbrev PolynomialRow := List Int

def addRows (a b : PolynomialRow) : PolynomialRow :=
  (List.range (max a.length b.length)).map (fun i => a[i]?.getD 0+b[i]?.getD 0)

def scaleRow (r : Int) (p : PolynomialRow) : PolynomialRow := p.map (r*·)

def multiplySmall (a b : PolynomialRow) : PolynomialRow :=
  a.zipIdx.foldl (fun sum (c,i) => addRows sum (List.replicate i 0 ++ scaleRow c b)) []

def cyclotomicSmall (m : Nat) : PolynomialRow :=
  if m=2 then [1,1] else if m=3 then [1,1,1] else if m=4 then [1,0,1]
  else if m=5 then [1,1,1,1,1] else [1,-1,1]

def reducedMultiplicationByX (modLower : PolynomialRow) (vec : PolynomialRow) : PolynomialRow :=
  let lead := vec[modLower.length-1]?.getD 0
  ((0::vec).take modLower.length).zipWith (·-·) (scaleRow lead modLower)

def allReducedPowers (modLower : PolynomialRow) (bound : Nat) : Array PolynomialRow :=
  ((List.range bound).foldl (fun rows _ =>
    rows.push (reducedMultiplicationByX modLower rows.back!))
    #[(1::List.replicate (modLower.length-1) 0)])

def gaussianResidue (modLower : PolynomialRow) (scale n k : Nat) : PolynomialRow :=
  let d := modLower.length
  let zero := List.replicate d 0
  let one := 1::List.replicate (d-1) 0
  let reducedPowers := allReducedPowers modLower (scale*k+d)
  let timesPower (e : Nat) (coeff : PolynomialRow) : PolynomialRow :=
    coeff.zipIdx.foldl (fun sum (c,i) =>
      addRows sum (scaleRow c reducedPowers[e+i]!)) zero
  let row := (List.range n).foldl (fun previous _ =>
    (List.range (k+1)).map fun j =>
      if j=0 then one else addRows (previous[j-1]?.getD zero)
        (timesPower (scale*j) (previous[j]?.getD zero))) [one]
  row[k]?.getD zero

def polynomialCongruence (m n : Nat) : Prop :=
  let phi := cyclotomicSmall m
  let cube := multiplySmall (multiplySmall phi phi) phi
  let modLower := cube.take (cube.length-1)
  let left := gaussianResidue modLower 1 (2*m*n) (m*n)
  let right := gaussianResidue modLower (m*m) (2*n) n
  let powers := allReducedPowers modLower (2*m)
  let correctionTerm := addRows (addRows powers[2*m]! (scaleRow (-2) powers[m]!)) powers[0]!
  let correction := scaleRow (Int.ofNat ((m*m-1)*n*n*Nat.choose (2*n-1) n)) correctionTerm
  (addRows (addRows (scaleRow 12 left) (scaleRow (-12) right)) correction).all (fun z => z==0) = true

def claim_1 : Prop := ∀ m : Fin 5, ∀ n : Fin 2, polynomialCongruence (m.val+2) (n.val+1)

end Audit.A1837
