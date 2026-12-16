import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s77

def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ),
    (∀ N : ℕ, (Φ N).Nonempty) →
    (∀ m : ℕ,
      Filter.Tendsto
        (fun N : ℕ =>
          ((((Φ N).image (fun n => n + m) \ Φ N) ∪
            (Φ N \ (Φ N).image (fun n => n + m))).card : ℝ) / ((Φ N).card : ℝ))
        Filter.atTop (nhds (0 : ℝ))) →
    ∃ f h : ℕ → ℂ,
      (Filter.limsup
        (fun N : ℕ =>
          ENNReal.ofReal ((∑ n ∈ Φ N, ‖f n‖ ^ 2) / ((Φ N).card : ℝ)))
        Filter.atTop) ^ ((1 : ℝ) / 2) < ⊤ ∧
      (Filter.limsup
        (fun N : ℕ =>
          ENNReal.ofReal ((∑ n ∈ Φ N, ‖h n‖ ^ 2) / ((Φ N).card : ℝ)))
        Filter.atTop) ^ ((1 : ℝ) / 2) < ⊤ ∧
      ¬ ∃ z : ℂ,
        Filter.Tendsto
          (fun N : ℕ =>
            (∑ n ∈ Φ N, f n * starRingEnd ℂ (h n)) / ((Φ N).card : ℂ))
          Filter.atTop (nhds z)

end Audit.A3307s77
