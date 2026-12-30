import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2678s12

def realRooted (p : Polynomial ℂ) : Prop :=
  (∀ n : ℕ, (p.coeff n).im = 0) ∧ (∀ z : ℂ, p.IsRoot z → z.im = 0)

def interlaces (g f : Polynomial ℂ) : Prop :=
  realRooted g ∧
  realRooted f ∧
  ∃ (n : ℕ) (α₀ β₀ : ℝ) (α β : ℕ → ℝ),
    g = Polynomial.C (α₀ : ℂ) * (∏ i ∈ Finset.Icc 1 (n - 1), (Polynomial.X - Polynomial.C (α i : ℂ))) ∧
    f = Polynomial.C (β₀ : ℂ) * (∏ i ∈ Finset.Icc 1 n, (Polynomial.X - Polynomial.C (β i : ℂ))) ∧
    (∀ i ∈ Finset.Icc 1 (n - 1), β i ≤ α i ∧ α i ≤ β (i + 1))

def commonInterlacing {k : ℕ} (f : Fin k → Polynomial ℂ) : Prop :=
  ∃ g : Polynomial ℂ, ∀ i : Fin k, interlaces g (f i)

def claim_1 : Prop :=
  ∀ (k : ℕ) (f : Fin k → Polynomial ℂ),
    (∀ i j : Fin k, (f i).natDegree = (f j).natDegree) →
    (∀ i : Fin k, (f i).leadingCoeff.im = 0 ∧ 0 < (f i).leadingCoeff.re) →
    (commonInterlacing f ↔
      ∀ lam : Fin k → ℝ,
        (∀ i : Fin k, 0 ≤ lam i) →
        (∑ i : Fin k, lam i) = 1 →
        realRooted (∑ i : Fin k, Polynomial.C (lam i : ℂ) * f i))

end Audit.A2678s12
