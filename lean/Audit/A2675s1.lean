import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2675s1

def claim_1 : Prop :=
  ∀ (d : ℕ), Even d → ∀ (Phi : Fin d → ℝ → ℝ),
    (∀ i, ContDiff ℝ ⊤ (Phi i)) →
    (∀ ts : Fin d → ℝ, (∀ s, ts s ∈ Set.Icc (0 : ℝ) 1) →
      Matrix.det (fun j s => iteratedDeriv (s.val + 1) (Phi j) (ts s)) ≠ 0) →
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      ∀ t : Fin d → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
        C1 * (∏ i, ∏ j ∈ Finset.univ.filter (fun j => j ≠ i), |t i - t j|) ≤
          |Matrix.det (fun i j => deriv (Phi i) (t j))| ∧
        |Matrix.det (fun i j => deriv (Phi i) (t j))| ≤
          C2 * (∏ i, ∏ j ∈ Finset.univ.filter (fun j => j ≠ i), |t i - t j|)

end Audit.A2675s1
