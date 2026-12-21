import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s10

open scoped Classical

noncomputable def kMatchings (m l t : ℕ) : Finset (Fin t → Finset (Fin m)) :=
  Finset.univ.filter fun B =>
    (∀ i : Fin t, (B i).card = l) ∧
    (∀ i j : Fin t, i ≠ j → Disjoint (B i) (B j))

noncomputable def intersectionSize {m t : ℕ}
    (G : Finset (Finset (Fin m))) (B : Fin t → Finset (Fin m)) : ℕ :=
  (Finset.univ.filter fun i : Fin t => B i ∈ G).card

def claim_1 : Prop :=
  ∀ (m l t : ℕ), 0 < l → 0 < t → t * l ≤ m →
    ∀ (G : Finset (Finset (Fin m))), (∀ A ∈ G, A.card = l) →
      let alpha : ℝ := (G.card : ℝ) / (Nat.choose m l : ℝ)
      let M : Finset (Fin t → Finset (Fin m)) := kMatchings m l t
      (M.sum fun B => (intersectionSize G B : ℝ)) / (M.card : ℝ) = alpha * (t : ℝ) ∧
      ∀ β : ℝ, 0 < β →
        (((M.filter fun B =>
            β * (t : ℝ) ≤ abs ((intersectionSize G B : ℝ) - alpha * (t : ℝ))).card : ℝ) /
          (M.card : ℝ)) ≤ 2 * alpha * (1 - alpha) / (β ^ 2 * (t : ℝ))

end Audit.A3526s10
