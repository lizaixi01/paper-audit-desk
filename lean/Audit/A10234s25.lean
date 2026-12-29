import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s25

open MeasureTheory
open scoped BigOperators

def scalarProd {p : ℕ} (t x : Fin p → ℝ) : ℝ :=
  ∑ j : Fin p, t j * x j

noncomputable def euclidNorm {p : ℕ} (x : Fin p → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin p, (x j) ^ 2)

noncomputable def charFunX {p q : ℕ}
    (μ : Measure ((Fin p → ℝ) × (Fin q → ℝ)))
    (t : Fin p → ℝ) : ℂ :=
  ∫ z, Complex.exp (Complex.I * (scalarProd t z.1 : ℂ)) ∂μ

noncomputable def charFunY {p q : ℕ}
    (μ : Measure ((Fin p → ℝ) × (Fin q → ℝ)))
    (s : Fin q → ℝ) : ℂ :=
  ∫ z, Complex.exp (Complex.I * (scalarProd s z.2 : ℂ)) ∂μ

noncomputable def uTerm {p q n : ℕ}
    (μ : Measure ((Fin p → ℝ) × (Fin q → ℝ)))
    (z : Fin n → (Fin p → ℝ) × (Fin q → ℝ))
    (t : Fin p → ℝ) (k : Fin n) : ℂ :=
  Complex.exp (Complex.I * (scalarProd t (z k).1 : ℂ)) - charFunX μ t

noncomputable def vTerm {p q n : ℕ}
    (μ : Measure ((Fin p → ℝ) × (Fin q → ℝ)))
    (z : Fin n → (Fin p → ℝ) × (Fin q → ℝ))
    (s : Fin q → ℝ) (k : Fin n) : ℂ :=
  Complex.exp (Complex.I * (scalarProd s (z k).2 : ℂ)) - charFunY μ s

noncomputable def xiTerm {p q n : ℕ}
    (z : Fin n → (Fin p → ℝ) × (Fin q → ℝ))
    (t : Fin p → ℝ) (s : Fin q → ℝ) : ℂ :=
  ((∑ k : Fin n,
      Complex.exp (Complex.I * (scalarProd t (z k).1 : ℂ) +
        Complex.I * (scalarProd s (z k).2 : ℂ))) / (n : ℂ)) -
    ((∑ k : Fin n, Complex.exp (Complex.I * (scalarProd t (z k).1 : ℂ))) / (n : ℂ)) *
      ((∑ k : Fin n, Complex.exp (Complex.I * (scalarProd s (z k).2 : ℂ))) / (n : ℂ))

noncomputable def meanUV {p q n : ℕ}
    (μ : Measure ((Fin p → ℝ) × (Fin q → ℝ)))
    (z : Fin n → (Fin p → ℝ) × (Fin q → ℝ))
    (t : Fin p → ℝ) (s : Fin q → ℝ) : ℂ :=
  (∑ k : Fin n, uTerm μ z t k * vTerm μ z s k) / (n : ℂ)

noncomputable def meanUmeanV {p q n : ℕ}
    (μ : Measure ((Fin p → ℝ) × (Fin q → ℝ)))
    (z : Fin n → (Fin p → ℝ) × (Fin q → ℝ))
    (t : Fin p → ℝ) (s : Fin q → ℝ) : ℂ :=
  ((∑ k : Fin n, uTerm μ z t k) / (n : ℂ)) *
    ((∑ k : Fin n, vTerm μ z s k) / (n : ℂ))

noncomputable def boundTerm {p q n : ℕ}
    (μ : Measure ((Fin p → ℝ) × (Fin q → ℝ)))
    (z : Fin n → (Fin p → ℝ) × (Fin q → ℝ))
    (t : Fin p → ℝ) (s : Fin q → ℝ) : ℝ :=
  ((4 : ℝ) / (n : ℝ) * (∑ k : Fin n, Complex.normSq (uTerm μ z t k))) *
    (((1 : ℝ) / (n : ℝ)) * (∑ k : Fin n, Complex.normSq (vTerm μ z s k)))

noncomputable def claim_1 : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q →
  ∀ (n : ℕ), 0 < n →
  ∀ (μ : Measure ((Fin p → ℝ) × (Fin q → ℝ))),
    IsProbabilityMeasure μ →
    Integrable (fun (z : (Fin p → ℝ) × (Fin q → ℝ)) => euclidNorm z.1) μ →
    Integrable (fun (z : (Fin p → ℝ) × (Fin q → ℝ)) => euclidNorm z.2) μ →
    ∀ (z : Fin n → (Fin p → ℝ) × (Fin q → ℝ)),
    ∀ (t : Fin p → ℝ), ∀ (s : Fin q → ℝ),
      (Complex.normSq (xiTerm z t s) ≤
        2 * Complex.normSq (meanUV μ z t s) +
          2 * Complex.normSq (meanUmeanV μ z t s)) ∧
      (2 * Complex.normSq (meanUV μ z t s) +
          2 * Complex.normSq (meanUmeanV μ z t s) ≤ boundTerm μ z t s)

end Audit.A10234s25
