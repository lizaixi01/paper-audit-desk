import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3308s15

noncomputable def fRatio (m n : ℕ) (lam : ℕ → ℕ → ℝ) (t : ℝ) : ℝ :=
  (∏ i ∈ Finset.Icc 1 m, Real.Gamma (1 + (∑ j ∈ Finset.Icc 1 n, lam i j) * t)) *
    (∏ j ∈ Finset.Icc 1 n, Real.Gamma (1 + (∑ i ∈ Finset.Icc 1 m, lam i j) * t)) /
    (∏ i ∈ Finset.Icc 1 m, ∏ j ∈ Finset.Icc 1 n, Real.Gamma (1 + lam i j * t)) ^ 2

def claim_1 : Prop :=
  ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
    ∀ (lam : ℕ → ℕ → ℝ),
      (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 n, 0 < lam i j) →
      StrictMonoOn (fRatio m n lam) (Set.Ioi 0) ∧
        ConvexOn ℝ (Set.Ioi 0) (fun t => Real.log (fRatio m n lam t)) ∧
        fRatio m n lam '' Set.Ioi 0 = Set.Ioi 1

end Audit.A3308s15
