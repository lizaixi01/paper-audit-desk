import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2787s31

/-- The denumerant d(n; a_1, …, a_k): the number of non-negative integer solutions
of n = x_1 a_1 + … + x_k a_k. -/
def d (k : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  Fintype.card { x : Fin k → Fin (n + 1) // ∑ i, (x i : ℕ) * a i = n }

/-- The weighted power sum s^{(μ)}_{λ,p}(a_1, …, a_k) = ∑_{d(n) ≤ p} λ^n n^μ. -/
noncomputable def wsum (lam : ℂ) (p μ k : ℕ) (a : ℕ → ℕ) : ℂ :=
  ∑' n : ℕ, if d k a n ≤ p then lam ^ n * (n : ℂ) ^ μ else 0

/-- The element m_i^{(p)} of the p-Apéry set: the least non-negative integer m with
(1) m ≡ i (mod a_1), (2) m ∈ S_p, i.e. d(m) > p, (3) m - a_1 ∉ S_p. -/
noncomputable def mAp (k : ℕ) (a : ℕ → ℕ) (p i : ℕ) : ℕ :=
  sInf {m : ℕ | m % a 0 = i % a 0 ∧ p < d k a m ∧ (m < a 0 ∨ d k a (m - a 0) ≤ p)}

/-- ℓ_i = (m_i^{(p)} - i) / a  for 1 ≤ i ≤ a - 1. -/
noncomputable def ell (k p i : ℕ) (a : ℕ → ℕ) : ℕ := (mAp k a p i - i) / a 0

/-- ℓ_0 = (m_0^{(p)} - a) / a. -/
noncomputable def ell0 (k p : ℕ) (a : ℕ → ℕ) : ℕ := (mAp k a p 0 - a 0) / a 0

def claim_1 : Prop :=
  ∀ (k p μ : ℕ), 2 ≤ k →
    ∀ (a : ℕ → ℕ), (∀ i < k, 0 < a i) → (∀ i < k, a 0 ≤ a i) →
      (Finset.univ.image (fun i : Fin k => a i)).gcd id = 1 →
      ∀ lam : ℂ, lam ≠ 0 → lam ^ (a 0) ≠ 1 →
        wsum lam p μ k a =
          (∑ i ∈ Finset.Ico 1 (a 0),
              ∑ j ∈ Finset.Ico 1 (ell k p i a + 1),
                lam ^ (mAp k a p i - j * a 0) * ((mAp k a p i - j * a 0 : ℕ) : ℂ) ^ μ)
          + ∑ j ∈ Finset.Ico 1 (ell0 k p a + 1),
              lam ^ (mAp k a p 0 - j * a 0) * ((mAp k a p 0 - j * a 0 : ℕ) : ℂ) ^ μ

end Audit.A2787s31
