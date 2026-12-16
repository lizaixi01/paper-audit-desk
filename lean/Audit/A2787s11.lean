import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2787s11

open Classical

/-- Number of non-negative integer solutions of x_1 a_1 + ⋯ + x_k a_k = n
(the denumerant d(n; a_1, ..., a_k) of the paper). -/
noncomputable def dnum (a : List ℕ) (n : ℕ) : ℕ :=
  Set.ncard {x : Fin a.length → ℕ | ∑ i, x i * a[i] = n}

/-- a_1 = min_{1 ≤ i ≤ k} a_i. -/
def aMin (a : List ℕ) : ℕ := a.foldr min (a.headD 0)

/-- m_i^{(p)} : the element of the p-Apéry set, i.e. the least non-negative integer m
with m ≡ i (mod a_1), m ∈ S_p and m - a_1 ∉ S_p. -/
noncomputable def mAp (a : List ℕ) (p i : ℕ) : ℕ :=
  sInf {m : ℕ | m ≡ i [MOD aMin a] ∧ p < dnum a m ∧ ¬ (p < dnum a (m - aMin a))}

/-- s_p^{(μ)}(a_1, ..., a_k) = ∑_{d(n) ≤ p} n^μ. -/
noncomputable def spow (a : List ℕ) (p μ : ℕ) : ℚ :=
  ∑' n : ℕ, if dnum a n ≤ p then (n : ℚ) ^ μ else 0

def claim_1 : Prop :=
  ∀ (a : List ℕ),
    2 ≤ a.length →
    (∀ x ∈ a, 0 < x) →
    a.foldr Nat.gcd 0 = 1 →
    ∀ p : ℕ,
      spow a p 6 =
        (1 / (7 * aMin a)) * ∑ i ∈ Finset.Ico 1 (aMin a), (mAp a p i : ℚ) ^ 7
          - (1 / 2) * ∑ i ∈ Finset.Ico 1 (aMin a), (mAp a p i : ℚ) ^ 6
          + ((aMin a : ℚ) / 2) * ∑ i ∈ Finset.Ico 1 (aMin a), (mAp a p i : ℚ) ^ 5
          - ((aMin a : ℚ) ^ 3 / 6) * ∑ i ∈ Finset.Ico 1 (aMin a), (mAp a p i : ℚ) ^ 3
          + ((aMin a : ℚ) ^ 5 / 42) * ∑ i ∈ Finset.Ico 1 (aMin a), (mAp a p i : ℚ)

end Audit.A2787s11
