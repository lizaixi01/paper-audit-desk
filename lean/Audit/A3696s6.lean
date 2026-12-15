import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3696s6

def claim_1 : Prop :=
  ∀ (p m S : ℕ) (hS : 1 ≤ S) (hSm : 3 * S ≤ m)
    (v : Fin m → EuclideanSpace ℝ (Fin p))
    (c : Fin m → ℝ) (T : Finset (Fin m))
    (hT : T.card ≤ S) (hc : Function.support c ⊆ T)
    (δ θ : ℝ)
    (hδ : δ + θ < 1),
    ∃ w : EuclideanSpace ℝ (Fin p),
      (∀ j ∈ T, inner ℝ w (v j) = c j) ∧
      ∀ j ∉ T,
        |inner ℝ w (v j)| ≤
          θ * ‖(fun j => c j)‖ /
            ((1 - δ - θ) * Real.sqrt (S : ℝ))

end Audit.A3696s6
