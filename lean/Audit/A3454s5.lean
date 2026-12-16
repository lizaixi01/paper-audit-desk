import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3454s5

def scaleGen {K : Type*} [Field K] (k n : ℕ)
    (G : Matrix (Fin k) (Fin n) K) (α : K) : Matrix (Fin k) (Fin n) K :=
  fun i j => if (j : ℕ) < k then G i j else α * G i j

def isLCD {K : Type*} [Field K] {n : ℕ}
    (C : Submodule K (Fin n → K)) : Prop :=
  ∀ b ∈ C, (∀ c ∈ C, ∑ i : Fin n, b i * c i = 0) → b = 0

def codeOf {K : Type*} [Field K] {n : ℕ}
    (G : Matrix (Fin n) (Fin n) K) : Submodule K (Fin n → K) :=
  Submodule.span K (Set.range (fun x : Fin n → K => G.mulVec x))

def claim_1 : Prop :=
  ∀ (K : Type*) [Fintype K] [Field K] (n : ℕ) (G : Matrix (Fin n) (Fin n) K),
    (∃ (p m : ℕ), Nat.Prime p ∧ 0 < m ∧ Fintype.card K = p ^ m) →
    (∀ (p : ℕ), Nat.Prime p → (∃ m, Fintype.card K = p ^ m) →
      p = 2 ∨ (∃ m, Nat.Prime p ∧ 0 < m ∧ Fintype.card K = p ^ m) →
      (p = 2 → n ≤ Fintype.card K - 2) ∧
      (p ≠ 2 → n ≤ (Fintype.card K - 3) / 2)) →
    ∃ α : K, α ≠ 0 ∧ isLCD (codeOf (scaleGen n n G α))

end Audit.A3454s5
