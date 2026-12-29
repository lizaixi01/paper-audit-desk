import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s22

noncomputable def learningTimeScale (learningRate : ℝ) : ℝ :=
  1 / learningRate

noncomputable def inputCorrelation (n1 p : ℕ)
    (x : Fin p → Fin n1 → ℝ) : Matrix (Fin n1) (Fin n1) ℝ :=
  fun i j =>
    (Finset.univ : Finset (Fin p)).sum
      (fun mu : Fin p => x mu i * x mu j)

noncomputable def inputOutputCorrelation (n1 n3 p : ℕ)
    (x : Fin p → Fin n1 → ℝ) (y : Fin p → Fin n3 → ℝ) :
    Matrix (Fin n3) (Fin n1) ℝ :=
  fun i j =>
    (Finset.univ : Finset (Fin p)).sum
      (fun mu : Fin p => y mu i * x mu j)

def IsPositiveSingularValue {n3 n1 : ℕ}
    (A : Matrix (Fin n3) (Fin n1) ℝ) (s : ℝ) : Prop :=
  0 < s ∧
  ∃ (u : Fin n3 → ℝ) (v : Fin n1 → ℝ),
    (Finset.univ : Finset (Fin n3)).sum (fun i : Fin n3 => u i * u i) = 1 ∧
    (Finset.univ : Finset (Fin n1)).sum (fun j : Fin n1 => v j * v j) = 1 ∧
    (∀ i : Fin n3,
      (Finset.univ : Finset (Fin n1)).sum (fun j : Fin n1 => A i j * v j) =
        s * u i) ∧
    (∀ j : Fin n1,
      (Finset.univ : Finset (Fin n3)).sum (fun i : Fin n3 => A i j * u i) =
        s * v j)

noncomputable def modeProductTrajectory (s tau u0 t : ℝ) : ℝ :=
  s * Real.exp (2 * s * t / tau) /
    (Real.exp (2 * s * t / tau) - 1 + s / u0)

def claim_1 : Prop :=
  ∀ (n1 n2 n3 p : ℕ) (x : Fin p → Fin n1 → ℝ)
    (y : Fin p → Fin n3 → ℝ) (s learningRate u0 : ℝ),
    0 < n1 →
    0 < n2 →
    0 < n3 →
    0 < p →
    (∀ i j : Fin n1,
      inputCorrelation n1 p x i j = if i = j then (1 : ℝ) else 0) →
    IsPositiveSingularValue (inputOutputCorrelation n1 n3 p x y) s →
    0 < learningRate →
    0 < u0 →
    u0 < s →
      let tau : ℝ := learningTimeScale learningRate;
      modeProductTrajectory s tau u0 0 = u0 ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt (modeProductTrajectory s tau u0)
          (2 * modeProductTrajectory s tau u0 t *
            (s - modeProductTrajectory s tau u0 t) / tau) t) ∧
      (∀ t : ℝ, 0 ≤ t →
        0 < modeProductTrajectory s tau u0 t ∧
          modeProductTrajectory s tau u0 t < s) ∧
      (∀ t1 t2 : ℝ, 0 ≤ t1 → t1 < t2 →
        modeProductTrajectory s tau u0 t1 <
          modeProductTrajectory s tau u0 t2) ∧
      Filter.Tendsto (fun t : ℝ => modeProductTrajectory s tau u0 t)
        Filter.atTop (nhds s)

end Audit.A10265s22
