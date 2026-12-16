import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s11

abbrev Sample (m l t : ℕ) := Fin t → Finset (Fin m)

abbrev IsMatching (m l t : ℕ) (x : Sample m l t) : Prop :=
  (∀ i, (x i).card = l) ∧ ∀ i j, i ≠ j → x i ∩ x j = ∅

noncomputable def MatchingSamples (m l t : ℕ) : Finset (Sample m l t) :=
  Finset.filter (IsMatching m l t) Finset.univ

def η (m l t : ℕ) (G : Finset (Finset (Fin m))) (i : Fin t)
    (x : Sample m l t) : ℝ :=
  if x i ∈ G then 1 else 0

noncomputable def MatchingMean (m l t : ℕ) (G : Finset (Finset (Fin m))) (i : Fin t) : ℝ :=
  (∑ x ∈ MatchingSamples m l t, η m l t G i x) /
    ((MatchingSamples m l t).card : ℝ)

noncomputable def MatchingCovariance (m l t : ℕ) (G : Finset (Finset (Fin m)))
    (i j : Fin t) : ℝ :=
  (∑ x ∈ MatchingSamples m l t, (η m l t G i x) * (η m l t G j x)) /
      ((MatchingSamples m l t).card : ℝ) -
    (MatchingMean m l t G i) * (MatchingMean m l t G j)

def claim_1 : Prop :=
  ∀ (m l t : ℕ), m ≥ t * l →
    ∀ G : Finset (Finset (Fin m)),
      G ⊆ Finset.univ.filter (fun A => A.card = l) →
      let α : ℝ := (G.card : ℝ) / (Nat.choose m l : ℝ)
      ∀ i j : Fin t, i ≠ j →
        |MatchingCovariance m l t G i j| ≤ α * (1 - α) / ((t : ℝ) - 1)

end Audit.A3526s11
