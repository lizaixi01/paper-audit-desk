import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s38

open scoped BigOperators

noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

noncomputable def withinSS {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  let μ : ℝ := sampleMean x
  ∑ i : Fin n, (x i - μ) ^ 2

noncomputable def pooledWithinVar {n1 n2 : ℕ} (x1 : Fin n1 → ℝ) (x2 : Fin n2 → ℝ) : ℝ :=
  (withinSS x1 + withinSS x2) / ((n1 : ℝ) + (n2 : ℝ) - 2)

noncomputable def twoSampleT {n1 n2 : ℕ} (x1 : Fin n1 → ℝ) (x2 : Fin n2 → ℝ) : ℝ :=
  (sampleMean x1 - sampleMean x2) /
    Real.sqrt (pooledWithinVar x1 x2 *
      ((1 : ℝ) / (n1 : ℝ) + (1 : ℝ) / (n2 : ℝ)))

noncomputable def featureMean {n1 n2 : ℕ} (x1 : Fin n1 → ℝ) (x2 : Fin n2 → ℝ) : ℝ :=
  ((∑ i : Fin n1, x1 i) + (∑ i : Fin n2, x2 i)) / ((n1 : ℝ) + (n2 : ℝ))

noncomputable def featureVar {n1 n2 : ℕ} (x1 : Fin n1 → ℝ) (x2 : Fin n2 → ℝ) : ℝ :=
  let μ : ℝ := featureMean x1 x2
  ((∑ i : Fin n1, (x1 i - μ) ^ 2) + (∑ i : Fin n2, (x2 i - μ) ^ 2)) /
    ((n1 : ℝ) + (n2 : ℝ) - 1)

noncomputable def featureSd {n1 n2 : ℕ} (x1 : Fin n1 → ℝ) (x2 : Fin n2 → ℝ) : ℝ :=
  Real.sqrt (featureVar x1 x2)

noncomputable def omegaScore {n1 n2 : ℕ} (x1 : Fin n1 → ℝ) (x2 : Fin n2 → ℝ) : ℝ :=
  ((n1 : ℝ) * sampleMean x1 - (n2 : ℝ) * sampleMean x2) / featureSd x1 x2

def claim_1 : Prop :=
  ∀ (n1 n2 p : ℕ),
    2 ≤ n1 → 2 ≤ n2 → 0 < p → n1 = n2 →
    ∀ (X1 : Fin n1 → Fin p → ℝ) (X2 : Fin n2 → Fin p → ℝ),
      (∀ j : Fin p, featureMean (fun i => X1 i j) (fun i => X2 i j) = 0) →
      (∀ j : Fin p, featureSd (fun i => X1 i j) (fun i => X2 i j) = 1) →
      (∀ j : Fin p, 0 < pooledWithinVar (fun i => X1 i j) (fun i => X2 i j)) →
      ∃ c : ℝ, (c ≠ 0 ∧ ∀ j : Fin p,
        omegaScore (fun i => X1 i j) (fun i => X2 i j) =
          c * twoSampleT (fun i => X1 i j) (fun i => X2 i j))

end Audit.A10236s38
