import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10716s1

open BigOperators MeasureTheory

 def claim_1 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (d K : ℕ)
    (f : (Fin d → ℝ) → ℝ)
    (grad : (Fin d → ℝ) → Fin d → ℝ)
    (L σ : Fin d → ℝ)
    (fstar f0 : ℝ)
    (x : ℕ → Ω → Fin d → ℝ)
    (stoch : ℕ → Ω → Fin d → ℝ)
    (nbatch : ℕ → ℕ) (delta : ℕ → ℝ) (N : ℕ),
    0 < d →
    0 < K →
    (∀ i, 0 ≤ L i) →
    (∀ i, 0 ≤ σ i) →
    (∀ u, fstar ≤ f u) →
    (∀ u v,
      |f v - (f u + ∑ i, grad u i * (v i - u i))| ≤
        (1 / 2 : ℝ) * ∑ i, L i * (v i - u i) ^ 2) →
    (∀ ω, f (x 0 ω) = f0) →
    (∀ k : Fin K,
      nbatch k.val = K ∧
      delta k.val = 1 / Real.sqrt ((∑ i, L i) * (K : ℝ)) ∧
      (∀ ω i,
        x (k.val + 1) ω i =
          x k.val ω i - delta k.val * Real.sign (stoch k.val ω i))) →
    N = K * K →
    (∀ k : Fin K, ∀ i : Fin d,
      (∫ ω, stoch k.val ω i ∂P) = (∫ ω, grad (x k.val ω) i ∂P) ∧
      (∫ ω, (stoch k.val ω i - grad (x k.val ω) i) ^ 2 ∂P)
        ≤ (σ i) ^ 2 / (K : ℝ)) →
    (∫ ω,
        (1 / (K : ℝ)) *
          ∑ k : Fin K, ∑ i : Fin d, |grad (x k.val ω) i| ∂P) ^ 2
      ≤
      (1 / Real.sqrt (N : ℝ)) *
        (Real.sqrt (∑ i, L i) * (f0 - fstar + 1 / 2) +
          2 * ∑ i, σ i) ^ 2

end Audit.A10716s1
