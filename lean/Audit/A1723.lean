import Mathlib.Data.Rat.Defs

set_option autoImplicit false

namespace Audit.A1723

def integralLinearFactor (r : Rat) (coeff : List Rat) : List Rat :=
  ((coeff.map (fun a => -r*a)) ++ [0]).zipWith (· + ·) (0 :: coeff)

def integralPoly (factors : List Rat) : List Rat :=
  factors.foldl (fun acc r => integralLinearFactor r acc) [1]

def integralPrimitive (coeff : List Rat) (x : Rat) : Rat :=
  (coeff.zipIdx.map (fun (c,j) => c*x^(j+1) / (Rat.ofInt (Int.ofNat (j+1))))).sum

def integralProductValue (factors : List Rat) (x : Rat) : Rat :=
  integralPrimitive (integralPoly factors) x

def printedProductFactors (initial : List Rat) (prev last : Rat) : List Rat :=
  let a := initial ++ [prev,last]
  let n := a.length + 1
  (a.headD prev / Rat.ofInt (Int.ofNat n)) :: a.drop 1

def claim_1 : Prop :=
  ∀ (before : List Rat) (prev last : Rat),
    (before ++ [prev,last]).Pairwise (· < ·) →
    let a := before ++ [prev,last]
    let n := Rat.ofInt (Int.ofNat (a.length + 1))
    let p := integralProductValue (printedProductFactors before prev last)
    n * (p last - p prev) = p prev - p last ∧ p prev - p last ≠ 0

end Audit.A1723
