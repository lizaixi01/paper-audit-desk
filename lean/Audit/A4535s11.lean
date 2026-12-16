import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s11

open MeasureTheory

abbrev Mat11 (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev Vec11 (d : ℕ) := Fin d → ℝ

noncomputable def lengthSq11 {d : ℕ} (x : Vec11 d) : ℝ :=
  ∑ a, (x a) ^ 2

def curvature11 {d : ℕ} (H : Mat11 d) (r : ℝ) : Prop :=
  ∀ x : Vec11 d, r * lengthSq11 x ≤ ∑ a, x a * H.mulVec x a

noncomputable def ell11 {d : ℕ} (H : Mat11 d) (p : Vec11 d) (k : Fin d)
    (U : Mat11 d) (v : Vec11 d) : ℝ :=
  H⁻¹.mulVec (U.mulVec (H⁻¹.mulVec p)) k - H⁻¹.mulVec v k

noncomputable def bound11 (n : ℕ) (lam pNorm sigma skew nu2 nu3 : ℝ) : ℝ :=
  let N : ℝ := n
  let a := (lam + 2 * pNorm) / lam ^ 3
  let c20 := a * (2 * (2 / Real.pi) ^ (1 / 6 : ℝ))
  let c21 := a * (2 + (2 : ℝ) ^ (2 / 3 : ℝ) / N ^ (1 / 6 : ℝ))
  let c30 := a * ((8 / Real.pi) ^ (1 / 6 : ℝ) / N ^ (1 / 3 : ℝ))
  let c31 := a * (2 / Real.sqrt N)
  let c4 := min (4 * nu2 ^ 2 / (lam ^ 2 * Real.sqrt N))
    ((16 * nu2 ^ 3 + 8 * nu3 ^ 3 / Real.sqrt N) / (lam ^ 3 * N))
  0.1393 + 2.3356 * skew ^ 3 +
    (1 / sigma) * ((c20 + c21 * skew) * nu2 ^ 2 + (c30 + c31 * skew) * nu3 ^ 2) + c4

noncomputable def draws11 {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    (m n : ℕ) : Measure (Fin m × Fin n → Z) :=
  Measure.pi (α := fun _ : Fin m × Fin n => Z) (fun _ => μ)

noncomputable def localH11 {Z : Type} {m n d : ℕ} (H : Z → Mat11 d)
    (i : Fin m) (ω : Fin m × Fin n → Z) : Mat11 d :=
  Matrix.of fun a b => (∑ j : Fin n, H (ω (i, j)) a b) / (n : ℝ)

noncomputable def localP11 {Z : Type} {m n d : ℕ} (p : Z → Vec11 d)
    (i : Fin m) (ω : Fin m × Fin n → Z) : Vec11 d :=
  fun a => (∑ j : Fin n, p (ω (i, j)) a) / (n : ℝ)

def claim_1 : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (d m n : ℕ) (B : Set (Fin m)) (H : Z → Mat11 d) (p : Z → Vec11 d)
    (lam : ℝ) (k : Fin d),
    0 < m → 0 < n → 0 < lam →
    (∀ a b : Fin d, Measurable (fun t => H t a b) ∧ Integrable (fun t => H t a b) μ) →
    (∀ a : Fin d, Measurable (fun t => p t a) ∧ Integrable (fun t => p t a) μ) →
    (∀ t : Z, curvature11 (H t) 0) →
    let HF : Mat11 d := Matrix.of fun a b => ∫ t, H t a b ∂μ
    let pF : Vec11 d := fun a => ∫ t, p t a ∂μ
    let P := draws11 μ m n
    curvature11 HF lam →
    (∀ i : Fin m, i ∉ B → ∀ᵐ ω ∂P, ∃ r : ℝ, 0 < r ∧ curvature11 (localH11 H i ω) r) →
    let U := fun t => H t - HF
    let v := fun t => p t - pF
    let L := fun t => ell11 HF pF k (U t) (v t)
    let Q := fun t => (∑ a, ∑ b, (U t a b) ^ 2) + lengthSq11 (v t)
    let sigma := Real.sqrt (∫ t, L t ^ 2 ∂μ)
    Integrable (fun t => L t ^ 2) μ →
    Integrable (fun t => |L t| ^ 3) μ →
    Integrable Q μ →
    Integrable (fun t => Q t ^ (3 / 2 : ℝ)) μ →
    0 < sigma →
    let nu2 := Real.sqrt (∫ t, Q t ∂μ)
    let nu3 := (∫ t, Q t ^ (3 / 2 : ℝ) ∂μ) ^ (1 / 3 : ℝ)
    let skew := (∫ t, |L t| ^ 3 ∂μ) ^ (1 / 3 : ℝ) / sigma
    let C := bound11 n lam (Real.sqrt (lengthSq11 pF)) sigma skew nu2 nu3
    let wStar := -(HF⁻¹.mulVec pF k)
    let wHat := fun (i : Fin m) (ω : Fin m × Fin n → Z) =>
      -((localH11 H i ω)⁻¹.mulVec (localP11 p i ω) k)
    ∀ (z : ℝ) (i : Fin m), i ∉ B →
      |(P {ω | (wHat i ω - wStar) / (sigma / Real.sqrt (n : ℝ)) ≤ z}).toReal -
        (ProbabilityTheory.gaussianReal 0 1 (Set.Iic z)).toReal| ≤ C / Real.sqrt (n : ℝ)

end Audit.A4535s11
