import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s11

structure PrimitiveDirichletCharacter (d : ℕ) where
  value : ℕ → ℂ
  zero_on_nonunits : ∀ a : ℕ, 1 < Nat.gcd a d → value a = 0
  periodic : ∀ a : ℕ, value a = value (a % d)
  completelyMultiplicative : ∀ a b : ℕ, value (a * b) = value a * value b
  value_one : value 1 = 1

structure DirichletCharacter (n : ℕ) where
  value : ℕ → ℂ
  conductor : ℕ
  primitive : PrimitiveDirichletCharacter conductor
  induced : ∀ a : ℕ,
    value a = if Nat.gcd a n = 1 then primitive.value a else 0

noncomputable def additiveCharacter (n : ℕ) (w : ℤ) (b : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (b : ℂ) / (n : ℂ))

def vectorGcd {k : ℕ} (v : Fin k → ℕ) : ℕ :=
  (List.ofFn v).foldl (fun acc x => Nat.gcd acc x) 0

noncomputable def zeroFrequencySum (n k : ℕ) (χ : DirichletCharacter n)
    (w : Fin k → ℤ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 n,
    ∑ b : Fin k → Finset.Icc 1 n,
      (Nat.gcd (Nat.gcd (a - 1) n) (vectorGcd (fun i => ((b i) : ℕ))) : ℂ) *
        χ.value a *
        ∏ i : Fin k, additiveCharacter n (w i) ((b i) : ℕ)

def sigmaK (k r : ℕ) : ℕ :=
  ∑ d ∈ Nat.divisors r, d ^ k

def claim_1 : Prop :=
  ∀ (n k : ℕ) (χ : DirichletCharacter n) (d : ℕ) (w : Fin k → ℤ),
    0 < n → 0 < k → d ∣ n → χ.conductor = d →
      (∀ i : Fin k, w i = 0) →
      zeroFrequencySum n k χ w =
        (Nat.totient n : ℂ) * (sigmaK k (n / d) : ℂ)

end Audit.A3485s11
