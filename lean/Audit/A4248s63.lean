import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4248s63

/-- Lemma 7.2 of arXiv:1204.6595v3:
Let μ be a non-increasing probability measure on [n], let T_1, ..., T_s and C_1, ..., C_t
be subsets of [n] with μ(T_i) ≤ λ and μ(C_j) ≤ 1 - c - η where c, η > 0, and let k ∈ [n]
with μ([k]) ≤ η c. Then there exists v ∈ [k, n] such that
(1/s) ∑ |T_i ∩ [v]| < (λ/η) v and (1/t) ∑ |C_j ∩ [v]| < (1 - c) v. -/
def claim_1 : Prop :=
  ∀ (n k s t : ℕ) (μ : ℕ → ℝ) (T : Fin s → Finset ℕ) (C : Fin t → Finset ℕ)
    (lam c η : ℝ),
    1 ≤ k → k ≤ n → 1 ≤ s → 1 ≤ t →
    0 < c → 0 < η →
    (∀ x ∈ Finset.Icc 1 n, 0 ≤ μ x) →
    (∑ x ∈ Finset.Icc 1 n, μ x = 1) →
    (∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ n → μ j ≤ μ i) →
    (∀ i : Fin s, T i ⊆ Finset.Icc 1 n) →
    (∀ j : Fin t, C j ⊆ Finset.Icc 1 n) →
    (∀ i : Fin s, ∑ x ∈ T i, μ x ≤ lam) →
    (∀ j : Fin t, ∑ x ∈ C j, μ x ≤ 1 - c - η) →
    (∑ x ∈ Finset.Icc 1 k, μ x ≤ η * c) →
    ∃ v : ℕ, k ≤ v ∧ v ≤ n ∧
      ((1 : ℝ) / (s : ℝ)) * (∑ i : Fin s, ((T i ∩ Finset.Icc 1 v).card : ℝ)) <
        (lam / η) * (v : ℝ) ∧
      ((1 : ℝ) / (t : ℝ)) * (∑ j : Fin t, ((C j ∩ Finset.Icc 1 v).card : ℝ)) <
        (1 - c) * (v : ℝ)

end Audit.A4248s63
