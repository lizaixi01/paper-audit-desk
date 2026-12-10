import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A1781

def residuePower (modulus : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel+1, base, exponent =>
    if exponent = 0 then 1 else
      let half := residuePower modulus fuel (base*base % modulus) (exponent/2)
      if exponent%2 = 0 then half else base*half % modulus

def unitInverse (p a : Nat) : Nat :=
  residuePower (p^3) 22 (a % p^3) (p^2*(p-1)-1)

def originalInputs : List Nat := [5,13,17,29,37,41]

def printedCongruence (p : Nat) : Prop :=
  let q := p^3
  let (_,left) := (List.range ((p-1)/2)).foldl (fun (term,total) j =>
    let k := j+1
    let next := term*(2*k-1)^3*(4*k-3)*unitInverse p (128*k^4) % q
    (next,(total+(6*k+1)*next)%q)) (1,1)
  let right := (List.range ((p-1)/4)).foldl (fun total j =>
    let k := j+1
    total*(2*k-1)*unitInverse p (2*k)%q) p
  left = right

def claim_1 : Prop := ∀ input ∈ originalInputs, printedCongruence input

end Audit.A1781
