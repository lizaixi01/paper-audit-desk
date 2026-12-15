import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s8

noncomputable def ptSet (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
    (fun p : ℕ × ℕ => 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ N)

noncomputable def edgeSet (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
    (fun p : ℕ × ℕ => 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 < N)

noncomputable def F0 (N : ℕ) (t : ℕ × ℕ → ℝ) : ℝ :=
  ∑ p ∈ edgeSet N,
    -(Real.exp (t p - t (p.1 + 1, p.2)) +
      Real.exp (t (p.1 + 1, p.2 + 1) - t p))

noncomputable def rowSumN (t : ℕ × ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 k, t (k, ℓ)

noncomputable def patternW0 (N : ℕ) : Set (ℕ × ℕ → ℝ) :=
  {t | ∀ k : ℕ, 1 ≤ k → k ≤ N → rowSumN t k = 0}

noncomputable def strictlyConcaveOnW0 (N : ℕ) : Prop :=
  ∀ x ∈ patternW0 N, ∀ y ∈ patternW0 N, x ≠ y →
    ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      F0 N (fun p => a * x p + b * y p) > a * F0 N x + b * F0 N y

noncomputable def uniqueMaximumOnW0 (N : ℕ) (t0 : ℕ × ℕ → ℝ) : Prop :=
  t0 ∈ patternW0 N ∧
  ∀ t ∈ patternW0 N, F0 N t ≤ F0 N t0 ∧ (F0 N t = F0 N t0 → t = t0)

noncomputable def claim_1 : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    strictlyConcaveOnW0 N ∧
    ∃ t0 : ℕ × ℕ → ℝ,
      uniqueMaximumOnW0 N t0 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ N → rowSumN t0 k = 0

end Audit.A3546s8
