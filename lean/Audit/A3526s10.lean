import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s10

noncomputable def vertexSet (m : ℕ) : Finset (Finset ℕ) := (Finset.range m).powerset

noncomputable def lSets (m l : ℕ) : Finset (Finset ℕ) :=
  (Finset.range m).powersetCard l

noncomputable def matchings (m l t : ℕ) : Finset (Finset (Finset ℕ)) :=
  ((lSets m l).powersetCard t).filter (fun B =>
    ∀ A ∈ B, ∀ C ∈ B, A ≠ C → Disjoint A C)

noncomputable def intersectionSize (G : Finset (Finset ℕ)) (B : Finset (Finset ℕ)) : ℕ :=
  (G ∩ B).card

noncomputable def matchingExpectation (m l t : ℕ) (G : Finset (Finset ℕ))
    (f : Finset (Finset ℕ) → ℝ) : ℝ :=
  (∑ B ∈ matchings m l t, f B) / (matchings m l t).card

noncomputable def matchingProbability (m l t : ℕ) (G : Finset (Finset ℕ))
    (event : Finset (Finset ℕ) → Prop) [DecidablePred event] : ℝ :=
  ((matchings m l t).filter event).card / (matchings m l t).card

noncomputable def claim_1 : Prop :=
  ∀ (m l t : ℕ) (G : Finset (Finset ℕ)),
    G ⊆ (Finset.range m).powersetCard l →
    m ≥ t * l →
    let α : ℝ := G.card / (Nat.choose m l)
    let η : Finset (Finset ℕ) → ℝ := fun B =>
      (intersectionSize G B : ℝ)
    matchingExpectation m l t G η = α * t ∧
      ∀ β : ℝ, 0 < β →
        matchingProbability m l t G (fun B => |η B - α * t| ≥ β * t) ≤
          2 * α * (1 - α) / (β ^ 2 * t)

end Audit.A3526s10
