import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3039s1

noncomputable def tensorVal {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (Eedges : Finset (V × V)) (qv : V → MvPolynomial (Fin k) ℝ)
    {n : ℕ} (M : Fin n → Fin n → ℝ) (xvec : Fin k → Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ idx : V → Fin n,
    (∏ v : V, MvPolynomial.eval (fun j => xvec j (idx v)) (qv v)) *
      ∏ e ∈ Eedges, M (idx e.1) (idx e.2)

def finiteMomentsAllOrders {k : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Fin k → ℝ) : Prop :=
  ∀ m : Fin k → ℕ, MeasureTheory.Integrable
    (fun ω => ∏ j : Fin k, (X ω j) ^ (m j)) μ

def wassersteinAll {k : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Fin k → ℝ)
    (xseq : ∀ n : ℕ, Fin k → Fin n → ℝ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∀ f : (Fin k → ℝ) → ℝ, Continuous f →
    (∃ C : ℝ, 0 < C ∧ ∀ x : Fin k → ℝ,
      |f x| ≤ C * (1 + (Real.sqrt (∑ j : Fin k, (x j) ^ 2)) ^ p)) →
    Filter.Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i : Fin n, f (fun j => xseq n j i))
      Filter.atTop (nhds (∫ ω, f (X ω) ∂μ))

def entryIndependence {n : ℕ} (μW : MeasureTheory.Measure (Fin n → Fin n → ℝ)) : Prop :=
  ∀ (s : Finset (Fin n × Fin n)) (hs : ∀ p ∈ s, p.1 ≤ p.2)
    (pw : (Fin n × Fin n) → ℕ),
    (∀ p ∈ s, MeasureTheory.Integrable
      (fun M => (M p.1 p.2) ^ (pw p)) μW) →
    (∫ M, ∏ p ∈ s, (M p.1 p.2) ^ (pw p) ∂μW) =
      ∏ p ∈ s, ∫ M, (M p.1 p.2) ^ (pw p) ∂μW

def generalizedWignerSeq
    (Sseq : ∀ n : ℕ, Fin n → Fin n → ℝ)
    (μW : ∀ n : ℕ, MeasureTheory.Measure (Fin n → Fin n → ℝ)) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ n : ℕ, ∀ i j : Fin n, Sseq n i j ≤ C) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ i : Fin n,
      |(n : ℝ)⁻¹ * ∑ j : Fin n, Sseq n i j - 1| < ε) ∧
    (∀ n : ℕ, MeasureTheory.IsProbabilityMeasure (μW n) ∧
      (∀ᵐ M ∂(μW n), ∀ i j : Fin n, M i j = M j i) ∧
      entryIndependence (μW n)) ∧
    (∀ n : ℕ, ∀ i j : Fin n,
      (∫ M, M i j ∂(μW n)) = 0 ∧
      (∫ M, (M i j) ^ 2 ∂(μW n)) = (n : ℝ)⁻¹ * Sseq n i j) ∧
    (∀ p : ℕ, 3 ≤ p → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ i j : Fin n, (n : ℝ) * (∫ M, |M i j| ^ p ∂(μW n)) < ε)

def varianceProfileUnaligned {k : ℕ}
    (xseq : ∀ n : ℕ, Fin k → Fin n → ℝ)
    (Sseq : ∀ n : ℕ, Fin n → Fin n → ℝ) : Prop :=
  ∀ q : MvPolynomial (Fin k) ℝ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ i : Fin n,
      |(n : ℝ)⁻¹ * ∑ j : Fin n,
          MvPolynomial.eval (fun a => xseq n a j) q * Sseq n i j -
        ((n : ℝ)⁻¹ * ∑ j : Fin n, MvPolynomial.eval (fun a => xseq n a j) q) *
          ((n : ℝ)⁻¹ * ∑ j : Fin n, Sseq n i j)| < ε

def claim_1 : Prop :=
  ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V]
    (Eedges : Finset (V × V)) (qv : V → MvPolynomial (Fin k) ℝ)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (X : Ω → Fin k → ℝ)
    (xseq : ∀ n : ℕ, Fin k → Fin n → ℝ)
    (Sseq : ∀ n : ℕ, Fin n → Fin n → ℝ)
    (μW : ∀ n : ℕ, MeasureTheory.Measure (Fin n → Fin n → ℝ)),
    (SimpleGraph.fromRel (fun a b => (a, b) ∈ Eedges)).IsTree →
    MeasureTheory.IsProbabilityMeasure μ →
    finiteMomentsAllOrders μ X →
    wassersteinAll μ X xseq →
    generalizedWignerSeq Sseq μW →
    varianceProfileUnaligned xseq Sseq →
    Filter.Tendsto
      (fun n : ℕ => tensorVal Eedges qv
        (fun i j => Sseq n i j / (n : ℝ)) (xseq n))
      Filter.atTop
      (nhds (∏ v : V, ∫ ω, MvPolynomial.eval (X ω) (qv v) ∂μ))

end Audit.A3039s1
