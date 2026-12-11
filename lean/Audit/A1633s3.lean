import Mathlib

set_option autoImplicit false

namespace Audit.A1633s3

noncomputable def derivativeCount {K : Type*} [Field K] [Fintype K]
    (f : K → K) (a b : K) : ℕ :=
  Nat.card {x : K // f (x + a) - f x = b}

noncomputable def differentialUniformity {K : Type*} [Field K] [Fintype K]
    (f : K → K) : ℕ :=
  sSup {k : ℕ | ∃ a b : K, a ≠ 0 ∧ derivativeCount f a b = k}

noncomputable def reducedSpectrum {K : Type*} [Field K] [Fintype K]
    (f : K → K) (i : ℕ) : ℕ :=
  Nat.card {b : K // derivativeCount f 1 b = i}

def claim_1 : Prop :=
  ∀ (p n : ℕ), p.Prime → Odd p →
    ∀ (K : Type*) [Field K] [Fintype K],
      Fintype.card K = p ^ n →
      let q := p ^ n
      let f : K → K := fun x => x ^ (q - 2)
      differentialUniformity f =
        (if p = 3 then 3 else if q % 3 = 2 then 2 else 4) ∧
      (p = 3 →
        reducedSpectrum f 0 = (3 ^ n - 1) / 2 ∧
        reducedSpectrum f 1 = 0 ∧
        reducedSpectrum f 2 = (3 ^ n - 3) / 2 ∧
        reducedSpectrum f 3 = 1) ∧
      (q % 3 = 2 →
        [reducedSpectrum f 0, reducedSpectrum f 1, reducedSpectrum f 2] =
          [(p ^ n - 1) / 2, 1, (p ^ n - 1) / 2]) ∧
      (q % 3 = 1 →
        [reducedSpectrum f 0, reducedSpectrum f 1, reducedSpectrum f 2,
          reducedSpectrum f 3, reducedSpectrum f 4] =
          [(p ^ n + 1) / 2, 1, (p ^ n - 5) / 2, 0, 1])

end Audit.A1633s3
