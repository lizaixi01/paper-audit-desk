import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s11

noncomputable def matchFinset (m l t : ℕ) : Finset (Fin t → Finset (Fin m)) := by
  classical
  exact Finset.univ.filter (fun B => (∀ i, (B i).card = l) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)))

noncomputable def uniformAverage (m l t : ℕ) (f : (Fin t → Finset (Fin m)) → ℝ) : ℝ :=
  (∑ ω ∈ matchFinset m l t, f ω) / ((matchFinset m l t).card : ℝ)

def matchingIndicator {m t : ℕ} (G : Finset (Finset (Fin m))) (i : Fin t)
    (ω : Fin t → Finset (Fin m)) : ℝ :=
  if ω i ∈ G then 1 else 0

def claim_1 : Prop :=
  ∀ (m l t : ℕ), m ≥ t * l →
    ∀ (G : Finset (Finset (Fin m))), (∀ F ∈ G, F.card = l) →
      ∀ (α : ℝ), α = (G.card : ℝ) / (Nat.choose m l : ℝ) →
        ∀ (i j : Fin t), i ≠ j →
          |uniformAverage m l t (fun ω => matchingIndicator G i ω * matchingIndicator G j ω) -
            uniformAverage m l t (matchingIndicator G i) *
              uniformAverage m l t (matchingIndicator G j)| ≤
            α * (1 - α) / ((t : ℝ) - 1)

end Audit.A3526s11
