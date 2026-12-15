import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s24

def IsMonomialPoly {σ : Type} {K : Type} [Field K]
    (f : MvPolynomial σ K) : Prop :=
  ∃ s : σ →₀ ℕ, ∃ c : K, c ≠ 0 ∧ f = MvPolynomial.monomial s c

def MonsIdealDegLeTwo {σ : Type} {K : Type} [Field K]
    (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ S : Set (MvPolynomial σ K), I = Ideal.span S ∧
    ∀ g ∈ S, IsMonomialPoly g ∧ MvPolynomial.totalDegree g ≤ 2

def AdjM {σ : Type} {K : Type} [Field K]
    (I : Ideal (MvPolynomial σ K)) (a b : σ) : Prop :=
  MvPolynomial.X a * MvPolynomial.X b ∈ I

def AssPow {σ : Type} {K : Type} [Field K]
    (I : Ideal (MvPolynomial σ K)) (t : ℕ)
    (p : Ideal (MvPolynomial σ K)) : Prop :=
  p.IsPrime ∧ ∃ c : MvPolynomial σ K,
    ∀ x : MvPolynomial σ K, x ∈ p ↔ x * c ∈ I ^ t

def IsMinPrimeM {σ : Type} {K : Type} [Field K]
    (I : Ideal (MvPolynomial σ K))
    (p : Ideal (MvPolynomial σ K)) : Prop :=
  p.IsPrime ∧ I ≤ p ∧ ∀ q : Ideal (MvPolynomial σ K),
    q.IsPrime → I ≤ q → p ≤ q

def OddCycleLen {σ : Type} {K : Type} [Field K]
    (I : Ideal (MvPolynomial σ K)) (m : ℕ) : Prop :=
  Odd m ∧ ∃ v : ℕ → σ,
    (∀ i j : ℕ, i < m → j < m → i ≠ j → v i ≠ v j) ∧
    (∀ i : ℕ, i + 1 < m → AdjM I (v i) (v (i + 1))) ∧
    AdjM I (v (m - 1)) (v 0)

def UniqueOddCycleLen {σ : Type} {K : Type} [Field K]
    (I : Ideal (MvPolynomial σ K)) : Prop :=
  ∃ k : ℕ, OddCycleLen I (2 * k + 1) ∧
    ∀ m : ℕ, OddCycleLen I m → m = 2 * k + 1

def IsLeafM {σ : Type} {K : Type} [Field K]
    (I : Ideal (MvPolynomial σ K)) (x : σ) : Prop :=
  ∃ y : σ, y ≠ x ∧ AdjM I x y ∧
    ∀ z : σ, AdjM I x z → z = y ∨ z = x

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] (σ : Type) [Fintype σ]
    (I : Ideal (MvPolynomial σ K)),
    MonsIdealDegLeTwo I →
    ∃ (AssStar : ℕ → Set (Ideal (MvPolynomial σ K))) (N : ℕ),
      1 ≤ N ∧
      (∀ t : ℕ, 1 ≤ t → ∀ p : Ideal (MvPolynomial σ K),
        p ∈ AssStar t → AssPow I t p ∧ ¬ IsMinPrimeM I p) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ p : Ideal (MvPolynomial σ K),
        p ∈ AssStar t → p ∈ AssStar (t + 1)) ∧
      (∀ p : Ideal (MvPolynomial σ K),
        AssPow I N p ↔ IsMinPrimeM I p ∨ p ∈ AssStar N) ∧
      (∀ k : ℕ, OddCycleLen I (2 * k + 1) →
        (∀ m : ℕ, OddCycleLen I m → 2 * k + 1 ≤ m) →
        N ≤ Fintype.card σ - k - Nat.card { x // IsLeafM I x }) ∧
      (UniqueOddCycleLen I →
        (∀ t : ℕ, 1 ≤ t → ∀ p : Ideal (MvPolynomial σ K),
          AssPow I t p ↔ IsMinPrimeM I p ∨ p ∈ AssStar t) ∧
        ∀ t : ℕ, 1 ≤ t → ∀ p : Ideal (MvPolynomial σ K),
          AssPow I t p → AssPow I (t + 1) p) ∧
      (∀ p : Ideal (MvPolynomial σ K), ∀ N₀ : ℕ, 1 ≤ N₀ →
        AssPow I N p → p ∈ AssStar N₀ →
        (∀ t : ℕ, 1 ≤ t → t < N₀ → p ∉ AssStar t) →
        ∀ t : ℕ, N₀ ≤ t → AssPow I t p)

end Audit.A3561s24
