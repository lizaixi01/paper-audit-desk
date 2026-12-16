import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s10

def evalLin {K : Type*} [Field K] (q n : ℕ) (a : ℕ → K) (x : K) : K :=
  ∑ i ∈ Finset.range n, a i * x ^ (q ^ i)

def isQPoly {K : Type*} [Field K] (q n : ℕ) (f : K → K) : Prop :=
  ∃ a : ℕ → K, ∀ x : K, f x = evalLin q n a x

def isPermQPoly {K : Type*} [Field K] (q n : ℕ) (f : K → K) : Prop :=
  isQPoly q n f ∧ Function.Bijective f

def codeH {K : Type*} [Field K] (q k s h : ℕ) (η : K) : Set (K → K) :=
  {f | ∃ a : ℕ → K, ∀ x : K, f x =
    (∑ i ∈ Finset.range k, a i * x ^ (q ^ (s * i))) +
      η * (a 0) ^ (q ^ h) * x ^ (q ^ (s * k))}

def normSN {K : Type*} [Field K] (q s n : ℕ) (η : K) : K :=
  ∏ i ∈ Finset.range n, η ^ (q ^ (s * i))

def codesEquivalent {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K]
    (q n : ℕ) (C₁ C₂ : Set (K → K)) : Prop :=
  ∃ L₁ L₂ : K → K, isPermQPoly q n L₁ ∧ isPermQPoly q n L₂ ∧
    ∃ ρ : K ≃+* K,
      (∀ y : Fq, ∃ z : Fq, ρ (algebraMap Fq K y) = algebraMap Fq K z) ∧
      C₂ = {z | ∃ f ∈ C₁, ∃ a : ℕ → K,
        (∀ x : K, f x = evalLin q n a x) ∧
        z = fun x : K => L₁ (evalLin q n (fun i => ρ (a i)) (L₂ x))}

def claim_1 : Prop :=
  ∀ (Fq K : Type*) [Field Fq] [Field K] [Algebra Fq K]
    [Fintype Fq] [Fintype K]
    (n k s t g h : ℕ) (η θ : K),
    0 < n ∧ 0 < k ∧ 0 < s ∧ 0 < t ∧ 0 < g ∧ 0 < h ∧
    1 < Fintype.card Fq ∧
    Module.finrank Fq K = n ∧
    Nat.gcd n s = 1 ∧ Nat.gcd n t = 1 ∧
    (k = 2 ∨ k + 2 = n) ∧
    normSN (Fintype.card Fq) s n η ≠ (-1 : K) ^ (n * k) ∧
    normSN (Fintype.card Fq) t n θ ≠ (-1 : K) ^ (n * k) ∧
    ¬ Int.ModEq (n : ℤ) (s : ℤ) (t : ℤ) ∧
    ¬ Int.ModEq (n : ℤ) (s : ℤ) (-(t : ℤ)) ∧
    ((η = 0 ∨ θ = 0) ∨ (n ≠ 5 ∧ η ≠ 0 ∧ θ ≠ 0)) →
    ¬ codesEquivalent (Fq := Fq) (K := K) (Fintype.card Fq) n
      (codeH (Fintype.card Fq) k s g η)
      (codeH (Fintype.card Fq) k t h θ)

end Audit.A3075s10
