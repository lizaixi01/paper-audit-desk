import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2675s4

def claim_1 : Prop :=
  ∀ (Phi : Fin 4 → ℝ → ℝ),
    (∀ i, ContDiff ℝ ⊤ (Phi i)) →
    ∀ c : ℝ, 0 < c →
    (∀ ts : Fin 4 → ℝ, (∀ s, ts s ∈ Set.Icc (0 : ℝ) 1) →
      Matrix.det (fun j s => iteratedDeriv (s.val + 1) (Phi j) (ts s)) ≠ 0) →
    (∀ t : ℝ, Phi 0 t = t ∧ Phi 1 t = t ^ 2) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, c < |iteratedDeriv 3 (Phi 2) t|) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, c < |iteratedDeriv 2 (Phi 2) t|) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      c < |iteratedDeriv 3 (Phi 2) s * iteratedDeriv 4 (Phi 3) t -
        iteratedDeriv 3 (Phi 3) s * iteratedDeriv 4 (Phi 2) t|)

end Audit.A2675s4
