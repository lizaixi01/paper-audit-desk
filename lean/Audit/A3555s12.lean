import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s12

abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

noncomputable def halfLineFrom (q v : R2) : Set R2 :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ x = q + t • v}

noncomputable def segmentsMeetingRay (P : Finset R2) (q v : R2) : Set (Finset R2) :=
  {s | s ⊆ P ∧ s.card = 2 ∧
    ((convexHull ℝ (↑s : Set R2)) ∩ halfLineFrom q v).Nonempty}

noncomputable def exposedRay (P : Finset R2) (q v : R2) : Prop :=
  v ≠ 0 ∧ ((segmentsMeetingRay P q v).ncard : ℝ) < (P.card : ℝ) ^ 2 / 9

def claim_1 : Prop :=
  ∀ (n : ℕ) (P : Finset R2), P.card = n →
    ∃ q : R2, ∀ v : R2, ¬ exposedRay P q v

end Audit.A3555s12
