import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3234s5

noncomputable def betaFn (lam : ℝ) (t : ℤ) : ℝ :=
  1 + (t : ℝ) * lam

noncomputable def MijkFn (lam : ℝ) (i j k : ℤ) : ℝ :=
  1 + ((i + j + 2 * k : ℤ) : ℝ) * lam +
    ((k ^ 2 + k * (i + j - 1) + i * j : ℤ) : ℝ) * lam ^ 2

noncomputable def indFn (t s : ℤ) : ℝ :=
  if t = s then 1 else 0

noncomputable def gammaEFn (lam : ℝ) (i j k t : ℤ) : ℝ :=
  (lam + MijkFn lam i j k)⁻¹ *
    (indFn t 0 * lam +
      indFn t 1 * ((i : ℝ) * lam * betaFn lam (j + k) +
        (k : ℝ) * lam * betaFn lam (j + k - 1)) +
      indFn t (i + k) * betaFn lam j +
      indFn t (i + k - 1) * ((k : ℝ) * lam))

noncomputable def gammaFFn (d : ℤ) (lam : ℝ) (i j k t : ℤ) : ℝ :=
  (((d : ℝ) - 1) * (lam + MijkFn lam i j k))⁻¹ *
    (indFn t 0 * ((i : ℝ) * lam * betaFn lam (j + k) +
        (k : ℝ) * lam * betaFn lam (j + k - 1)) +
      indFn t 1 * (((d : ℝ) - 1) * lam +
        ((d : ℝ) - 2) * ((i : ℝ) * lam * betaFn lam (j + k) +
          (k : ℝ) * lam * betaFn lam (j + k - 1))) +
      indFn t (i + k - 2) *
        (((i + k - 1 : ℤ) : ℝ) * (k : ℝ) * lam) +
      indFn t (i + k - 1) *
        (((d - i - k : ℤ) : ℝ) * (k : ℝ) * lam +
          ((i + k : ℤ) : ℝ) * (j : ℝ) * lam) +
      indFn t (i + k) *
        (((d - 1 - i - k : ℤ) : ℝ) * (j : ℝ) * lam +
          ((i + k : ℤ) : ℝ)) +
      indFn t (i + k + 1) * ((d - 1 - i - k : ℤ) : ℝ))

def claim_1 : Prop :=
  ∀ (d i j k t : ℤ) (lam : ℝ),
    2 ≤ d →
    0 ≤ i → i ≤ d - 1 →
    0 ≤ j → j ≤ d - 1 →
    0 ≤ k → k ≤ d - 1 →
    0 < lam →
    gammaEFn lam i j k t =
      (lam + MijkFn lam i j k)⁻¹ *
        (indFn t 0 * lam +
          indFn t 1 * ((i : ℝ) * lam * betaFn lam (j + k) +
            (k : ℝ) * lam * betaFn lam (j + k - 1)) +
          indFn t (i + k) * betaFn lam j +
          indFn t (i + k - 1) * ((k : ℝ) * lam)) ∧
    gammaFFn d lam i j k t =
      (((d : ℝ) - 1) * (lam + MijkFn lam i j k))⁻¹ *
        (indFn t 0 * ((i : ℝ) * lam * betaFn lam (j + k) +
            (k : ℝ) * lam * betaFn lam (j + k - 1)) +
          indFn t 1 * (((d : ℝ) - 1) * lam +
            ((d : ℝ) - 2) * ((i : ℝ) * lam * betaFn lam (j + k) +
              (k : ℝ) * lam * betaFn lam (j + k - 1))) +
          indFn t (i + k - 2) *
            (((i + k - 1 : ℤ) : ℝ) * (k : ℝ) * lam) +
          indFn t (i + k - 1) *
            (((d - i - k : ℤ) : ℝ) * (k : ℝ) * lam +
              ((i + k : ℤ) : ℝ) * (j : ℝ) * lam) +
          indFn t (i + k) *
            (((d - 1 - i - k : ℤ) : ℝ) * (j : ℝ) * lam +
              ((i + k : ℤ) : ℝ)) +
          indFn t (i + k + 1) * ((d - 1 - i - k : ℤ) : ℝ))

end Audit.A3234s5
