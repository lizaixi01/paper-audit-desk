import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s37

def claim_1 : Prop :=
  ∀ (m l t : ℕ), m ≥ t * l →
  ∀ (G : Finset (Finset (Fin m))), (∀ A ∈ G, A.card = l) →
  ∀ (β : ℝ), β > 0 →
  let lSets : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard l
  let matchings : Finset (Finset (Finset (Fin m))) :=
    (lSets.powersetCard t).filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
  let α : ℝ := (G.card : ℝ) / (lSets.card : ℝ)
  let badEvent : Finset (Finset (Finset (Fin m))) :=
    matchings.filter (fun M => |((M ∩ G).card : ℝ) - α * (t : ℝ)| ≥ 2 * β * Real.sqrt (t : ℝ))
  (badEvent.card : ℝ) / (matchings.card : ℝ) ≤ 2 * Real.exp (-(β^2 / 2))

end Audit.A3526s37
