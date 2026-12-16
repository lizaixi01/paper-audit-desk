import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4888s4

open scoped Classical

abbrev Pt := EuclideanSpace ℝ (Fin 2)
abbrev Quad := Pt × Pt × Pt × Pt

noncomputable def translationQuads (P : Finset Pt) : Finset Quad :=
  (P ×ˢ P ×ˢ P ×ˢ P).filter fun q =>
    q.1 ≠ q.2.1 ∧ q.2.2.1 - q.1 = q.2.2.2 - q.2.1

noncomputable def translations (P : Finset Pt) (k : ℕ) : Finset Pt :=
  ((P ×ˢ P).image (fun q => q.2 - q.1)).filter fun v =>
    k ≤ (P ∩ P.image (fun x => x + v)).card

def claim_1 : Prop :=
  (∀ P : Finset Pt, (translationQuads P).card ≤ P.card^3) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset Pt) (k : ℕ), 2 ≤ k → k ≤ P.card →
    ((translations P k).card : ℝ) < C * ((P.card : ℝ)^3 / (k : ℝ)^2)

end Audit.A4888s4
