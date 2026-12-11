import Mathlib

set_option autoImplicit false

namespace Audit.A1633s12

open Classical

noncomputable def chiFn {K : Type*} [Field K] [Fintype K] (x : K) : ℤ :=
  if x = 0 then 0 else if assessed : ∃ y : K, y * y = x then 1 else -1

noncomputable def fuFn {K : Type*} [Field K] (q : ℕ) (u x : K) : K :=
  u * x ^ ((q - 1) / 2 - 1) + x ^ (q - 2)

noncomputable def diffCountFn {K : Type*} [Field K] [Fintype K] (F : K → K) (a b : K) : ℕ :=
  (Finset.univ.filter fun x : K => F (x + a) - F x = b).card

noncomputable def diffUnifFn {K : Type*} [Field K] [Fintype K] (F : K → K) : ℕ :=
  ((Finset.univ.filter fun a : K => a ≠ 0) ×ˢ Finset.univ).sup
    fun pair : K × K => diffCountFn F pair.1 pair.2

noncomputable def specFn {K : Type*} [Field K] [Fintype K] (F : K → K) (i : ℕ) : ℕ :=
  (((Finset.univ.filter fun a : K => a ≠ 0) ×ˢ Finset.univ).filter
    fun pair : K × K => diffCountFn F pair.1 pair.2 = i).card

noncomputable def gammaFn {K : Type*} [Field K] [Fintype K] : ℤ :=
  ∑ x : K, chiFn (x * (x + 1) * (x + 4))

def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type*) [Field K] [Fintype K],
    Nat.Prime p → Odd p → Odd n → 0 < n → p % 4 = 3 → p ^ n % 4 = 3 →
    7 ≤ p ^ n → Fintype.card K = p ^ n →
    diffUnifFn (fuFn (p ^ n) (1 : K)) = diffUnifFn (fuFn (p ^ n) (-1 : K)) ∧
    (∀ i : ℕ, specFn (fuFn (p ^ n) (1 : K)) i =
      specFn (fuFn (p ^ n) (-1 : K)) i) ∧
    diffUnifFn (fuFn (p ^ n) (1 : K)) = (p ^ n + 1) / 4 ∧
    diffUnifFn (fuFn (p ^ n) (-1 : K)) = (p ^ n + 1) / 4 ∧
    ∀ F : K → K,
      F = fuFn (p ^ n) (1 : K) ∨ F = fuFn (p ^ n) (-1 : K) →
      (specFn F 0 : ℚ) =
        ((p : ℚ) ^ n - 1) *
          ((p : ℚ) ^ n + 1 - (gammaFn (K := K) : ℚ)) / 8 ∧
      (specFn F 1 : ℚ) =
        ((p : ℚ) ^ n - 1) *
          (2 * (p : ℚ) ^ n - 2 + (gammaFn (K := K) : ℚ)) / 4 ∧
      (specFn F 2 : ℚ) =
        ((p : ℚ) ^ n - 1) *
          ((p : ℚ) ^ n + 1 - (gammaFn (K := K) : ℚ)) / 8 ∧
      specFn F 3 = 0 ∧
      (∀ i : ℕ, 3 ≤ i → i ≤ (p ^ n - 3) / 4 → specFn F i = 0) ∧
      specFn F ((p ^ n - 3) / 4) = 0 ∧
      specFn F ((p ^ n + 1) / 4) = p ^ n - 1

end Audit.A1633s12
