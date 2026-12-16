import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s11

noncomputable def weightOf (c : Fin 242 → ZMod 3) : ℕ :=
  (Finset.univ.filter fun t => c t ≠ 0).card

noncomputable def hammingDist (c₁ c₂ : Fin 242 → ZMod 3) : ℕ :=
  (Finset.univ.filter fun t => c₁ t ≠ c₂ t).card

noncomputable def codeWord (π : GaloisField 3 5) (a b : GaloisField 3 5) : Fin 242 → ZMod 3 :=
  fun t => Algebra.trace (ZMod 3) (GaloisField 3 5)
    (a * (-π) ^ (t : ℕ) + b * π ^ (41 * (t : ℕ)))

noncomputable def codeSet (π : GaloisField 3 5) : Set (Fin 242 → ZMod 3) :=
  {c | ∃ a b, c = codeWord π a b}

noncomputable def codeSub (π : GaloisField 3 5) : Submodule (ZMod 3) (Fin 242 → ZMod 3) :=
  Submodule.span (ZMod 3) (codeSet π)

noncomputable def countWeight (π : GaloisField 3 5) (i : ℕ) : ℕ :=
  Nat.card {c : Fin 242 → ZMod 3 // c ∈ codeSet π ∧ weightOf c = i}

noncomputable def weightEnumerator (π : GaloisField 3 5) : Polynomial ℕ :=
  ∑ i ∈ Finset.range 243, (countWeight π i : Polynomial ℕ) * Polynomial.X ^ i

def claim_1 : Prop :=
  ∀ π : GaloisField 3 5, IsPrimitiveRoot π 242 →
    0 < 5 ∧ 0 < 4 ∧ Nat.gcd 5 4 = 1 ∧ Odd (5 / Nat.gcd 5 4) ∧
    3 ≤ 5 / Nat.gcd 5 4 ∧ Nat.Prime 3 ∧ Odd 3 ∧
    Module.finrank (ZMod 3) (codeSub π) = 6 ∧
    (∀ c₁ ∈ codeSet π, ∀ c₂ ∈ codeSet π, c₁ ≠ c₂ → 153 ≤ hammingDist c₁ c₂) ∧
    (∃ c ∈ codeSet π, weightOf c = 153) ∧
    weightEnumerator π =
      1 + ((21780 : ℕ) : Polynomial ℕ) ^ 153 + 19844 * Polynomial.X ^ 162 + 17424 * Polynomial.X ^ 171

end Audit.A3473s11
