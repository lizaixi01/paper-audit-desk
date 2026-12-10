import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1779

def residuePower (modulus : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel+1, base, exponent =>
    if exponent = 0 then 1 else
      let half := residuePower modulus fuel (base*base % modulus) (exponent/2)
      if exponent%2 = 0 then half else base*half % modulus

def unitInverse (p a : Nat) : Nat :=
  residuePower (p^3) 16 (a % p^3) (p^2*(p-1)-1)

def originalInputs : List (Nat × Nat) :=
  [(3,7),(3,13),(4,5),(4,13),(5,11),(6,7),(6,13),(10,11),(12,13)]

def gammaUnitProduct (p q : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel+1, first, len =>
    if len = 0 then 1 else
    if len = 1 then if first%p = 0 then 1 else first%q else
      let half := len/2
      gammaUnitProduct p q fuel first half *
        gammaUnitProduct p q fuel (first+half) (len-half) % q

def printedCongruence (input : Nat × Nat) : Prop :=
  let (n,p) := input
  let q := p^3
  let r := unitInverse p n
  let (_,_,value) := (List.range (p-1)).foldl (fun (a,b,total) j =>
    let k := j+1
    let nextA := a*(n*k-1) % q
    let nextB := b*(n*k) % q
    let term := residuePower q 16 (nextA * unitInverse p nextB % q) n
    (nextA,nextB,(total+term)%q)) (1,1,1)
  let unsignedGamma := gammaUnitProduct p q 16 1 (r-1)
  let gamma := if r%2 = 0 then unsignedGamma else (q-unsignedGamma)%q
  (value + residuePower q 16 gamma n) % q = 0

def claim_1 : Prop := ∀ input ∈ originalInputs, printedCongruence input

end Audit.A1779
