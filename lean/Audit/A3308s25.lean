import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3308s25

noncomputable def completelyMonotonicOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ k : ℕ, ∀ x ∈ I, 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k f x

noncomputable def bernsteinOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ x ∈ I, 0 ≤ f x) ∧ completelyMonotonicOn (deriv f) I

noncomputable def gammaRatioFn (m n : ℕ) (lam : Fin m → Fin n → ℝ)
    (α : Fin m → ℝ) (β : Fin n → ℝ) (ρ : ℝ) (t : ℝ) : ℝ :=
  ((∏ i : Fin m, Real.Gamma (1 + α i * t)) *
    (∏ j : Fin n, Real.Gamma (1 + β j * t))) /
    (∏ i : Fin m, ∏ j : Fin n, Real.Gamma (1 + lam i j * t)) ^ ρ

def claim_1 : Prop :=
  ∀ (m n : ℕ) (lam : Fin m → Fin n → ℝ) (α : Fin m → ℝ) (β : Fin n → ℝ) (ρ : ℝ),
    (∀ i j, 0 < lam i j) →
    (∀ i, α i = ∑ j : Fin n, lam i j) →
    (∀ j, β j = ∑ i : Fin m, lam i j) →
    bernsteinOn
      (fun t => deriv (fun s => Real.log (gammaRatioFn m n lam α β ρ s)) t)
      (Set.Ioi 0)

end Audit.A3308s25
