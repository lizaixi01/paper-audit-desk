import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s51

open scoped BigOperators

def isOrthonormalFamily (n r : ℕ) (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ k l : Fin r,
    (∑ i : Fin n, u k i * u l i) = if k = l then 1 else 0

def obeysSizeBound (n r : ℕ) (muB : ℝ) (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ k : Fin r, ∀ i : Fin n, |u k i| ^ 2 ≤ muB / (n : ℝ)

def rankOneSum (n r : ℕ) (u v : Fin r → Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  fun i j => ∑ k : Fin r, u k i * v k j

def infinityNormEq {n : ℕ} (A : Fin n → Fin n → ℝ) (c : ℝ) : Prop :=
  (∀ i j : Fin n, |A i j| ≤ c) ∧
    (∃ i j : Fin n, |A i j| = c)

def claim_1 : Prop :=
  ∀ (n r : ℕ) (muB : ℝ),
    0 < n → 0 < r → r ≤ n → 0 < muB →
    ∀ (u v : Fin r → Fin n → ℝ),
      isOrthonormalFamily n r u →
      isOrthonormalFamily n r v →
      obeysSizeBound n r muB u →
      obeysSizeBound n r muB v →
      (∃ i j : Fin n, ∀ k : Fin r,
        u k i = v k j ∧ |u k i| = Real.sqrt (muB / (n : ℝ))) →
      infinityNormEq (rankOneSum n r u v) (muB * (r : ℝ) / (n : ℝ))

end Audit.A10219s51
