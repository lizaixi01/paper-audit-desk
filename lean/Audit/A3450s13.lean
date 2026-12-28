import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s13

noncomputable def positionSliceCard {X : Type} {k : ℕ}
    (S : Finset (Fin k → X)) (j : Fin k) (x : X) : ℕ :=
  Set.ncard {s : Fin k → X | s ∈ S ∧ s j = x}

noncomputable def IsHomogeneous {X : Type} {k : ℕ}
    (S : Finset (Fin k → X)) : Prop :=
  ∀ (j : Fin k) (x y : X),
    positionSliceCard S j x = positionSliceCard S j y

def HasNoRepeatedElements {X : Type} {k : ℕ}
    (S : Finset (Fin k → X)) : Prop :=
  ∀ (s : Fin k → X), s ∈ S → Function.Injective s

noncomputable def monochromaticCount {X : Type} {k r : ℕ}
    (S : Finset (Fin k → X)) (c : X → Fin r) : ℕ :=
  Set.ncard {s : Fin k → X |
    s ∈ S ∧ (∀ (j l : Fin k), c (s j) = c (s l))}

noncomputable def sumColourProducts {X : Type} {k r : ℕ}
    (g : Fin r → X → ℝ) (s : Fin k → X) : ℝ :=
  ∑ i : Fin r, (∏ j : Fin k, g i (s j))

noncomputable def expectationOver {X : Type} (S : Finset X) (f : X → ℝ) : ℝ :=
  (S.sum f) / (S.card : ℝ)

noncomputable def goodPointCount {X : Type} [Fintype X] {r : ℕ}
    (g : Fin r → X → ℝ) : ℕ :=
  Set.ncard {x : X | (1 / 2 : ℝ) ≤ (∑ i : Fin r, g i x)}

def claim_1 : Prop :=
  ∀ (k r : ℕ), 0 < k → 0 < r →
  ∀ (β : ℝ), 0 < β →
  ∀ (X : Type) [Fintype X],
  ∀ (S : Finset (Fin k → X)),
    S.Nonempty →
    IsHomogeneous S →
    HasNoRepeatedElements S →
    (∀ (c : X → Fin r),
      β * (S.card : ℝ) ≤ (monochromaticCount S c : ℝ)) →
    ∃ (δ : ℝ), 0 < δ ∧
      (∀ (g : Fin r → X → ℝ),
        (∀ (i : Fin r) (x : X), 0 ≤ g i x ∧ g i x ≤ 1) →
        ((1 - δ) * (Fintype.card X : ℝ) ≤ (goodPointCount g : ℝ)) →
        β / ((2 : ℝ) ^ (k + 1)) ≤
          expectationOver S (fun s => sumColourProducts g s))

end Audit.A3450s13
