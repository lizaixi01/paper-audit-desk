import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5220

noncomputable def qiS (i m : ℕ) : ℝ :=
  (1 / (m.factorial : ℝ)) *
    ∑ ℓ ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (m - ℓ) * (m.choose ℓ : ℝ) * (ℓ ^ i : ℝ)

noncomputable def qiM (j k i : ℕ) : ℝ :=
  Matrix.det fun r c : Fin j =>
    if c.val = 0 then
      (1 / ((i + r.val - 1).factorial : ℝ)) * (k.choose (i + r.val) : ℝ)
    else if r.val ≤ c.val then
      qiS (i + c.val + 1) (i + r.val)
    else 0

noncomputable def qiA (k i : ℕ) : ℝ :=
  (-1 : ℝ) ^ (i ^ 2 + 1) * |qiM (k - i + 1) k i|

noncomputable def qiB (k i : ℕ) : ℝ :=
  (-1 : ℝ) ^ (i - 1) * qiA k i

noncomputable def qiLambda (i m : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * ((m - 1).factorial : ℝ) * qiS (i + 1) m

noncomputable def qiMu (i m : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m + 1) * ((m - 1).factorial : ℝ) * qiS (i + 1) m

noncomputable def qiF (t : ℝ) : ℝ := (Real.exp t - 1)⁻¹

noncomputable def qiG (t : ℝ) : ℝ := (1 - Real.exp (-t))⁻¹

noncomputable def qiHplus (k : ℕ) (t : ℝ) : ℝ := ((Real.exp t - 1) ^ k)⁻¹

noncomputable def qiHminus (k : ℕ) (t : ℝ) : ℝ := ((1 - Real.exp (-t)) ^ k)⁻¹

def claim_1 : Prop :=
  ∀ i k : ℕ, 0 < i → i ≤ k →
    ∀ t : ℝ, t ≠ 0 →
      qiHminus k t =
        1 + ∑ i ∈ Finset.Icc 1 k, qiA k i * iteratedDeriv (i - 1) qiF t

def claim_2 : Prop :=
  ∀ k : ℕ, 0 < k →
    ∀ t : ℝ, t ≠ 0 →
      qiHminus k t =
        ∑ i ∈ Finset.Icc 1 k, qiA k i * iteratedDeriv (i - 1) qiG t

def claim_3 : Prop :=
  ∀ i k : ℕ, 0 < i → i ≤ k →
    ∀ t : ℝ, t ≠ 0 →
      qiHplus k t =
        ∑ i ∈ Finset.Icc 1 k, qiB k i * iteratedDeriv (i - 1) qiF t

def claim_4 : Prop :=
  ∀ k : ℕ, 0 < k →
    ∀ t : ℝ, t ≠ 0 →
      qiHplus k t =
        1 + ∑ i ∈ Finset.Icc 1 k, qiB k i * iteratedDeriv (i - 1) qiG t

def claim_5 : Prop :=
  ∀ i : ℕ,
    ∀ t : ℝ, t ≠ 0 →
      iteratedDeriv i qiF t =
        ∑ m ∈ Finset.Icc 1 (i + 1),
          qiLambda i m * ((Real.exp t - 1) ^ m)⁻¹

def claim_6 : Prop :=
  ∀ i : ℕ, 0 < i →
    ∀ t : ℝ, t ≠ 0 →
      iteratedDeriv i qiG t =
        ∑ m ∈ Finset.Icc 1 (i + 1),
          qiLambda i m * ((Real.exp t - 1) ^ m)⁻¹

def claim_7 : Prop :=
  ∀ i : ℕ,
    ∀ t : ℝ, t ≠ 0 →
      iteratedDeriv i qiG t =
        ∑ m ∈ Finset.Icc 1 (i + 1),
          qiMu i m * ((1 - Real.exp (-t)) ^ m)⁻¹

def claim_8 : Prop :=
  ∀ i : ℕ, 0 < i →
    ∀ t : ℝ, t ≠ 0 →
      iteratedDeriv i qiF t =
        ∑ m ∈ Finset.Icc 1 (i + 1),
          qiMu i m * ((1 - Real.exp (-t)) ^ m)⁻¹

end Audit.A5220
