import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s5

noncomputable def claimFinAvg {X : Type} [Fintype X] (h : X → ℝ) : ℝ :=
  (∑ x : X, h x) / (Fintype.card X : ℝ)

noncomputable def claimAvgInner {X : Type} [Fintype X] (f g : X → ℝ) : ℝ :=
  claimFinAvg (fun x : X => f x * g x)

noncomputable def claimCoordSlice {X : Type} {k : ℕ} [DecidableEq X]
    (S : Finset (Fin k → X)) (j : Fin k) (x : X) : Finset (Fin k → X) :=
  S.filter (fun s => s j = x)

noncomputable def claimHomogeneous {X : Type} {k : ℕ} [DecidableEq X]
    (S : Finset (Fin k → X)) : Prop :=
  ∀ (j : Fin k) (x y : X),
    (claimCoordSlice S j x).card = (claimCoordSlice S j y).card

noncomputable def claimTupleProd {X : Type} {k : ℕ} (f : X → ℝ) (s : Fin k → X) : ℝ :=
  ∏ i : Fin k, f (s i)

noncomputable def claimTupleAvg {X : Type} {k : ℕ}
    (S : Finset (Fin k → X)) (f : X → ℝ) : ℝ :=
  (∑ s ∈ S, claimTupleProd f s) / (S.card : ℝ)

noncomputable def claimJthConv {X : Type} {k : ℕ} [DecidableEq X]
    (S : Finset (Fin k → X)) (j : Fin k)
    (h : Fin k → X → ℝ) (x : X) : ℝ :=
  (∑ s ∈ claimCoordSlice S j x,
      ∏ i : Fin k, if i = j then (1 : ℝ) else h i (s i))
    / ((claimCoordSlice S j x).card : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (k : ℕ)
    (S : Finset (Fin k → X)),
    claimHomogeneous S →
      ∀ (f g : X → ℝ),
        abs (claimTupleAvg S f - claimTupleAvg S g) ≤
          ∑ j : Fin k,
            abs (claimAvgInner (fun x : X => f x - g x)
              (claimJthConv S j
                (fun (i : Fin k) (x : X) => if i < j then g x else f x)))

end Audit.A3450s5
