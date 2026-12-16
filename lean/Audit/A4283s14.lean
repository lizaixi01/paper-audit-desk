import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4283s14

open scoped BigOperators
open MeasureTheory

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

noncomputable def hermiteBasis (n : ℕ) (x : ℝ) : ℝ :=
  let p : Polynomial ℝ := (Polynomial.hermite n).map (Int.castRingHom ℝ)
  (2 : ℝ) ^ ((n : ℝ) / 2) * p.eval (Real.sqrt 2 * x) /
    Real.sqrt ((2 : ℝ) ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi)

noncomputable def gueKernel (n : ℕ) (x y : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * (n : ℝ))) *
    Real.exp (-(x ^ 2 + y ^ 2) / (4 * (n : ℝ))) *
    (∑ j : Fin n,
      hermiteBasis j.val (x / Real.sqrt (2 * (n : ℝ))) *
        hermiteBasis j.val (y / Real.sqrt (2 * (n : ℝ))))

def claim_1 : Prop :=
  ∀ (n k : ℕ) (Z : ℝ) (x : Fin k → ℝ),
    0 < n → 1 ≤ k → k ≤ n → 0 < Z →
    (∫ y : Fin n → ℝ, gueJointDensity n Z y) = 1 →
    gueMarginal n k Z x =
      (Matrix.of fun i j : Fin k => gueKernel n (x i) (x j)).det

end Audit.A4283s14
