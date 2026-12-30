import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2678s8

def claim_1 : Prop :=
  ∃ η θ : ℝ, η ≥ 2 ∧ θ > 0 ∧
    ∀ (d m : ℕ) (w : ℕ → EuclideanSpace ℂ (Fin d)),
      (∀ i ∈ Finset.Icc (1 : ℕ) m, ‖w i‖ ≤ 1) →
      (∀ u : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 →
        Finset.sum (Finset.Icc (1 : ℕ) m)
          (fun i => ‖@Inner.inner ℂ _ _ u (w i)‖ ^ (2 : ℕ)) = η) →
      ∃ S : ℕ → Finset ℕ,
        Disjoint (S 1) (S 2) ∧ S 1 ∪ S 2 = Finset.Icc (1 : ℕ) m ∧
        (∀ u : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 →
          ∀ j ∈ ({1, 2} : Finset ℕ),
            Finset.sum (S j)
              (fun i => ‖@Inner.inner ℂ _ _ u (w i)‖ ^ (2 : ℕ)) ≤ η - θ)

end Audit.A2678s8
