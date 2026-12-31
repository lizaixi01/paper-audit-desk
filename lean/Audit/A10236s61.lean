import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s61

noncomputable def gaussianMatrixMeasure (n p : ℕ) :
    MeasureTheory.Measure ((Fin n × Fin p) → ℝ) :=
  MeasureTheory.Measure.pi
    (fun _ : Fin n × Fin p => ProbabilityTheory.gaussianReal 0 1)

noncomputable def subGram {n p q : ℕ} (z : (Fin n × Fin p) → ℝ)
    (ι : Fin q → Fin p) (i k : Fin n) : ℝ :=
  (1 / (q : ℝ)) * ∑ j : Fin q, z (i, ι j) * z (k, ι j)

noncomputable def rayleighSet {n : ℕ} (a : Fin n → Fin n → ℝ) : Set ℝ :=
  {r : ℝ | ∃ v : Fin n → ℝ,
    (∑ i : Fin n, v i * v i) ≠ 0 ∧
    r = (∑ i : Fin n, ∑ k : Fin n, v i * a i k * v k) /
      (∑ i : Fin n, v i * v i)}

noncomputable def eigMax {n : ℕ} (a : Fin n → Fin n → ℝ) : ℝ :=
  sSup (rayleighSet a)

noncomputable def eigMin {n : ℕ} (a : Fin n → Fin n → ℝ) : ℝ :=
  sInf (rayleighSet a)

noncomputable def gaussianConcentrationProperty (n p : ℕ) : Prop :=
  ∃ c : ℝ, ∃ c1 : ℝ, ∃ C1 : ℝ,
    1 < c ∧ 1 < c1 ∧ 0 < C1 ∧
    ∀ (q : ℕ) (ι : Fin q → Fin p),
      Function.Injective ι →
      c * (n : ℝ) < (q : ℝ) →
      (q : ℝ) ≤ (p : ℝ) →
      gaussianMatrixMeasure n p
        {z : (Fin n × Fin p) → ℝ |
          eigMax (subGram (n := n) (p := p) (q := q) z ι) > c1 ∧
          eigMin (subGram (n := n) (p := p) (q := q) z ι) < 1 / c1}
        ≤ ENNReal.ofReal (Real.exp (-(C1 * (n : ℝ))))

noncomputable def claim_1 : Prop :=
  ∀ n p : ℕ, 0 < n → n < p → gaussianConcentrationProperty n p

end Audit.A10236s61
