import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s9

def normSnS {K : Type} [Field K] (q n s : Nat) (eta : K) : K :=
  eta ^ (Finset.sum (Finset.range n) (fun i => (q ^ s) ^ i))

def Hset {K : Type} [Field K] (q k s h : Nat) (eta : K) : Set (K → K) :=
  {f | ∃ a : Nat → K, f = fun x =>
    (Finset.sum (Finset.range k) (fun i => a i * x ^ (q ^ (s * i)))) +
      eta * (a 0) ^ (q ^ h) * x ^ (q ^ (s * k))}

def IsPermQPoly {K : Type} [Field K] (q n : Nat) (L : K → K) : Prop :=
  ∃ c : Nat → K, Function.Bijective L ∧
    ∀ x : K, L x = Finset.sum (Finset.range n) (fun i => c i * x ^ (q ^ i))

def EquivTwisted {K : Type} [Field K] (p q n k s t g h : Nat) (eta theta : K) : Prop :=
  ∃ L₁ L₂ : K → K, ∃ tau : Nat,
    IsPermQPoly q n L₁ ∧ IsPermQPoly q n L₂ ∧
    Hset q k t h theta =
      {f | ∃ a : Nat → K, f = fun x =>
        L₁ ((Finset.sum (Finset.range k)
            (fun i => (a i) ^ (p ^ tau) * (L₂ x) ^ (q ^ (s * i)))) +
          eta ^ (p ^ tau) * ((a 0) ^ (p ^ tau)) ^ (q ^ g) *
            (L₂ x) ^ (q ^ (s * k)))}

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p q m n k s t g h : Nat) (eta theta : K),
    Nat.Prime p →
    q = p ^ m →
    Fintype.card K = q ^ n →
    0 < n →
    0 < k →
    0 < s →
    0 < t →
    0 < g →
    0 < h →
    Nat.gcd n s = 1 →
    Nat.gcd n t = 1 →
    normSnS q n s eta ≠ (-1 : K) ^ (n * k) →
    normSnS q n t theta ≠ (-1 : K) ^ (n * k) →
    s % n ≠ t % n →
    (s + t) % n ≠ 0 →
    ((eta = 0 ∧ theta = 0 ∧ 1 < k ∧ k < n - 1) →
      ¬ EquivTwisted p q n k s t g h eta theta) ∧
    ((eta = 0 ∧ theta ≠ 0 ∧ 2 < k ∧ k < n - 2) →
      ¬ EquivTwisted p q n k s t g h eta theta) ∧
    ((eta ≠ 0 ∧ theta ≠ 0 ∧ 2 < k ∧ k < n - 2) →
      ¬ EquivTwisted p q n k s t g h eta theta)

end Audit.A3075s9
