import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s58

def claim_1 : Prop :=
  let isFolner (Φ : ℕ → Finset ℕ) : Prop :=
    (∀ N : ℕ, (Φ N).Nonempty) ∧
      ∀ m : ℕ,
        Filter.Tendsto
          (fun N : ℕ =>
            ((symmDiff ((Φ N).image (fun n : ℕ => n + m)) (Φ N)).card : ℝ) / ((Φ N).card : ℝ))
          Filter.atTop (nhds (0 : ℝ))
  let besSeminorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ENNReal :=
    (Filter.limsup
      (fun N : ℕ =>
        ENNReal.ofReal (((1 : ℝ) / ((Φ N).card : ℝ)) * ∑ n ∈ Φ N, ‖f n‖ ^ (2 : ℕ)))
      Filter.atTop) ^ ((1 : ℝ) / (2 : ℝ))
  ∀ (Φ Ψ : ℕ → Finset ℕ),
    isFolner Φ →
    isFolner Ψ →
    (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᶠ N in Filter.atTop, Ψ N = Φ (σ N)) →
    ∀ f : ℕ → ℂ, besSeminorm Ψ f ≤ besSeminorm Φ f

end Audit.A3307s58
