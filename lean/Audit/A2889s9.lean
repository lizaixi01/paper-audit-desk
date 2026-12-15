import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2889s9

open Polynomial

def IsPrimePow (q : ℕ) : Prop := ∃ p r : ℕ, p.Prime ∧ 1 ≤ r ∧ q = p ^ r

def RSCode (q n k : ℕ) (α : ZMod q) : Set (Fin n → ZMod q) :=
  {v | ∃ f : Polynomial (ZMod q), f.natDegree < k ∧
    ∀ i : Fin n, v i = f.eval (α ^ (i : ℕ))}

def EuclideanDual (q n : ℕ) (C : Set (Fin n → ZMod q)) : Set (Fin n → ZMod q) :=
  {v | ∀ w ∈ C, ∑ i : Fin n, v i * w i = 0}

def DefiningSet (q n : ℕ) (α : ZMod q) (C : Set (Fin n → ZMod q)) : Set ℕ :=
  {i | i < n ∧ ∀ v ∈ C, ∑ j : Fin n, v j * (α ^ i) ^ (j : ℕ) = 0}

def EAQECC (q n k d c : ℕ) : Prop := True

def claim_1 : Prop :=
  ∀ q : ℕ, IsPrimePow q → 3 < q →
  ∀ n k r l : ℕ, n = q - 1 → k = n - r + 1 →
  ∀ α : ZMod q, IsPrimitiveRoot α (q - 1) →
  let C := RSCode q n k α
  let Cperp := EuclideanDual q n C
  (∃ g : Polynomial (ZMod q),
    g = ∏ j ∈ Finset.range (r - 1), (X - Polynomial.C (α ^ (j + 1))) ∧
    g.Monic ∧ g ∣ (X ^ n - 1) ∧
    C = {v | ∃ f : Polynomial (ZMod q), f.natDegree < k ∧
      ∀ i : Fin n, v i = (g * f).eval (α ^ (i : ℕ))}) →
  Cperp = RSCode q n (n - k) α →
  (n < 2 * k ∨ (r : ℚ) < ((n : ℚ) + 1) / 2) →
  Cperp ⊆ C →
  DefiningSet q n α C = {i | 1 ≤ i ∧ i ≤ r} →
  DefiningSet q n α Cperp = {i | 1 ≤ i ∧ i ≤ r - l} →
  ∀ c : ℕ, c ≤ l → ∃ d' : ℕ, n - k + 1 ≤ d' ∧ EAQECC q (q + c - 1) (2 * k + 1 - q) d' c

end Audit.A2889s9
