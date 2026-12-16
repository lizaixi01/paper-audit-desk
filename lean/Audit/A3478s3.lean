import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s3

noncomputable def IsProbabilityMass {a b : Nat} (p : Fin a → Fin b → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧ (∑ i : Fin a, ∑ j : Fin b, p i j = 1)

noncomputable def XMarginal {a b : Nat} (p : Fin a → Fin b → ℝ) (i : Fin a) : ℝ :=
  ∑ j : Fin b, p i j

noncomputable def YMarginal {a b : Nat} (p : Fin a → Fin b → ℝ) (j : Fin b) : ℝ :=
  ∑ i : Fin a, p i j

noncomputable def EntropyY {a b : Nat} (p : Fin a → Fin b → ℝ) : ℝ :=
  -∑ j : Fin b,
    if 0 < YMarginal p j then YMarginal p j * Real.log (YMarginal p j) else 0

noncomputable def ConditionalEntropyY {a b : Nat} (p : Fin a → Fin b → ℝ) (i : Fin a) : ℝ :=
  let px := XMarginal p i
  if px = 0 then 0 else
    -∑ j : Fin b,
      if 0 < p i j / px then (p i j / px) * Real.log (p i j / px) else 0

noncomputable def ConditionalProbability {a b : Nat} (p : Fin a → Fin b → ℝ)
    (i : Fin a) (E : Finset (Fin b)) : ℝ :=
  let px := XMarginal p i
  if px = 0 then 0 else (∑ j ∈ E, p i j) / px

noncomputable def PH (ε : ℝ) (H : Nat) : Nat :=
  ∏ p ∈ Finset.filter Nat.Prime (Finset.Icc ⌊(ε ^ 2) * (H : ℝ) / 2⌋₊ ⌊(ε ^ 2) * (H : ℝ)⌋₊), p

def claim_1 : Prop :=
  ∀ (ε : ℝ) (N Hplus Hsel : Nat → Nat)
    (dist : ∀ hm : Nat, Fin (N (Hsel hm)) → Fin (PH ε (Hsel hm)) → ℝ)
    (xsel : ∀ hm : Nat, Fin (N (Hsel hm)))
    (Esel : ∀ hm : Nat, Finset (Fin (PH ε (Hsel hm)))),
    0 < ε →
    (∀ hm : Nat, IsProbabilityMass (dist hm)) →
    (∀ hm : Nat, hm ≤ Hsel hm ∧ Hsel hm ≤ Hplus hm) →
    (∀ hm : Nat, 1 < Hsel hm ∧ 0 < PH ε (Hsel hm) ∧ 0 < N (Hsel hm)) →
    (∀ δ : ℝ, 0 < δ → ∃ K : Nat, ∀ hm : Nat, K ≤ hm →
      |EntropyY (dist hm) - Real.log (PH ε (Hsel hm) : ℝ)| ≤ δ ∧
      (∑ j : Fin (PH ε (Hsel hm)),
        |YMarginal (dist hm) j - 1 / (PH ε (Hsel hm) : ℝ)|) ≤ δ) →
    (∀ hm : Nat, 0 < XMarginal (dist hm) (xsel hm)) →
    (∀ δ : ℝ, 0 < δ → ∃ K : Nat, ∀ hm : Nat, K ≤ hm →
      EntropyY (dist hm) - ConditionalEntropyY (dist hm) (xsel hm) ≤
        δ * (Hsel hm : ℝ) / Real.log (Hsel hm : ℝ)) →
    (∀ hm : Nat, ((Esel hm).card : ℝ) ≤
      Real.exp (-(ε ^ 7) * (Hsel hm : ℝ) / Real.log (Hsel hm : ℝ)) *
        (PH ε (Hsel hm) : ℝ)) →
    ∀ δ : ℝ, 0 < δ → ∃ K : Nat, ∀ hm : Nat, K ≤ hm →
      ConditionalProbability (dist hm) (xsel hm) (Esel hm) ≤ δ

end Audit.A3478s3
