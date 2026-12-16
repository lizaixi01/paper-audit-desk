import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4283s15

open scoped BigOperators
open MeasureTheory

noncomputable def semicircleDensity (x : ℝ) : ℝ :=
  if |x| ≤ 2 then Real.sqrt (4 - x ^ 2) / (2 * Real.pi) else 0

noncomputable def dysonSineKernel (x y : ℝ) : ℝ :=
  Real.sin (Real.pi * (x - y)) / (Real.pi * (x - y))

noncomputable def gueJointDensity (n : ℕ) (Z : ℝ) (x : Fin n → ℝ) : ℝ :=
  Z ^ (-(n : ℝ) / 2) *
    (∏ i : Fin n, ∏ j : Fin n, if i < j then |x i - x j| ^ 2 else 1) *
    Real.exp (-(∑ i : Fin n, x i ^ 2) / (2 * (n : ℝ)))

noncomputable def appendVec {n k : ℕ} (h : k ≤ n) (x : Fin k → ℝ)
    (y : Fin (n - k) → ℝ) (i : Fin n) : ℝ :=
  if hi : i.val < k then x ⟨i.val, hi⟩
  else y ⟨i.val - k, by omega⟩

noncomputable def gueMarginal (n k : ℕ) (Z : ℝ) (x : Fin k → ℝ) : ℝ :=
  if h : k ≤ n then
    ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) *
      ∫ y : Fin (n - k) → ℝ, gueJointDensity n Z (appendVec h x y)
  else 0

def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ Z : ℕ → ℝ,
    (∀ n : ℕ, k ≤ n → 0 < Z n ∧
      (∫ y : Fin n → ℝ, gueJointDensity n (Z n) y) = 1) →
    ∀ (u : ℝ) (t : Fin k → ℝ), -2 < u → u < 2 →
    Filter.Tendsto
      (fun n : ℕ => gueMarginal n k (Z n)
        (fun i : Fin k => (n : ℝ) * u + t i / semicircleDensity u) /
          semicircleDensity u ^ k)
      Filter.atTop
      (nhds (Matrix.of fun i j : Fin k => dysonSineKernel (t i) (t j)).det)

end Audit.A4283s15
