import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s7

def trMap {K : Type} [Field K] (q n : ℕ) (x : K) : K :=
  ∑ i ∈ Finset.range n, x ^ (q ^ i)

def IsPCN {K : Type} [Field K] [Fintype K] [DecidableEq K] (F : K → K) (c : K) : Prop :=
  ∀ a b : K, Fintype.card {x : K // F (x + a) - c * F x = b} = 1

def IsLinPerm {K : Type} [Field K] (p q : ℕ) (L : K → K) : Prop :=
  Function.Bijective L ∧
  ∃ t : ℕ, ∃ a : ℕ → K,
    (∀ i : ℕ, i < t → a i ^ q = a i) ∧
    ∀ x : K, L x = ∑ i ∈ Finset.range t, a i * x ^ (p ^ i)

def claim_1 : Prop :=
  ∀ p m n : ℕ, p.Prime → 0 < m → 0 < n →
  ∀ K : Type, [Field K] → [Fintype K] → [DecidableEq K] →
    Fintype.card K = (p ^ m) ^ n → CharP K p →
  ∀ L : K → K, IsLinPerm p (p ^ m) L →
  ∀ γ : K, γ ≠ 0 → trMap (p ^ m) n γ = 0 →
  ∀ c : K, c ≠ 1 → trMap (p ^ m) n (L γ / (1 - c)) = 0 →
    IsPCN (fun x : K => L x + L γ * (trMap (p ^ m) n x) ^ (p ^ m - 1)) c

end Audit.A3475s7
