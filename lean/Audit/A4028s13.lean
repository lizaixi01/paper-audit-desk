import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4028s13

private noncomputable def alpha {m n : ℕ} (lam : Fin m → Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin n, lam i j

private noncomputable def beta {m n : ℕ} (lam : Fin m → Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin m, lam i j

private noncomputable def gammaRatio (m n : ℕ) (lam : Fin m → Fin n → ℝ) (ρ t : ℝ) : ℝ :=
  ((∏ i : Fin m, Real.Gamma (1 + alpha lam i * t)) *
    (∏ j : Fin n, Real.Gamma (1 + beta lam j * t))) /
  (∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + lam i j * t)) ^ ρ

private def CompletelyMonotonicOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ ⊤ f I ∧ ∀ k : ℕ, ∀ x ∈ I, 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k f x

private def IsBernsteinOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ x ∈ I, 0 ≤ f x) ∧
  ContDiffOn ℝ ⊤ f I ∧
  CompletelyMonotonicOn (deriv f) I

/-- Theorem 4.1 (2) of arXiv:1911.05883:
When ρ = 2, [ln f_{m,n;λ,α,β;2}(t)]' is a Bernstein function on (0, ∞) and maps (0, ∞) onto
(0, ln((∏ αᵢ^{αᵢ} ∏ βⱼ^{βⱼ}) / (∏∏ λᵢⱼ^{λᵢⱼ})²)). -/
def claim_1 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
  ∀ (lam : Fin m → Fin n → ℝ), (∀ i j, 0 < lam i j) →
    let logf : ℝ → ℝ := fun t => Real.log (gammaRatio m n lam 2 t)
    let d1 : ℝ → ℝ := deriv logf
    let upper : ℝ :=
      Real.log
        (((∏ i : Fin m, (alpha lam i) ^ (alpha lam i)) *
          (∏ j : Fin n, (beta lam j) ^ (beta lam j))) /
         (∏ i : Fin m, ∏ j : Fin n, (lam i j) ^ (lam i j)) ^ (2 : ℕ))
    IsBernsteinOn d1 (Set.Ioi 0) ∧
    d1 '' Set.Ioi 0 = Set.Ioo 0 upper

end Audit.A4028s13
