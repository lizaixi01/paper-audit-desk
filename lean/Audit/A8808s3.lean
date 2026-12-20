import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8808s3

def claim_1 : Prop :=
  ∃ L : ℝ, 0 < L ∧
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ (ℓ : ℕ), 2 ≤ ℓ →
        ∀ (X : Type) [Fintype X] [DecidableEq X],
          ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
            ∀ (H : Finset (Finset X)), H.Nonempty →
              (∀ e ∈ H, e.card ≤ ℓ) →
              (¬ ∃ (G : Finset (Finset X)),
                (∀ e ∈ H, ∃ s ∈ G, s ⊆ e) ∧
                (∑ s ∈ G, p ^ s.card) ≤ (1 / 2 : ℝ)) →
              (let m := min (Fintype.card X)
                (Nat.floor (L * p * Real.log (ℓ : ℝ) * (Fintype.card X : ℝ)))
               let subsets := Finset.powerset (Finset.univ : Finset X)
               let all := subsets.filter (fun A => A.card = m)
               let good := all.filter (fun A => ∃ e ∈ H, e ⊆ A)
               (good.card : ℝ) / (all.card : ℝ) ≥ 1 - ε ℓ)

end Audit.A8808s3
