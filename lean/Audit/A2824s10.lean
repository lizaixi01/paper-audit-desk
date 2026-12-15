import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s10

universe u v

noncomputable def paperSupDist {X : Type u} (f g : X → ℝ) : ℝ :=
  sSup (Set.range (fun x : X => |f x - g x|))

def paperDelta {X : Type u} [MetricSpace X] : Set (X → ℝ) :=
  {f : X → ℝ | ∀ x y : X, dist x y ≤ f x + f y}

def paperExtremal {X : Type u} [MetricSpace X] : Set (X → ℝ) :=
  {f : X → ℝ | f ∈ paperDelta ∧
    ∀ g : X → ℝ, g ∈ paperDelta → (∀ x : X, g x ≤ f x) → g = f}

def paperHull {X : Type u} [MetricSpace X] : Type u :=
  {f : X → ℝ // f ∈ paperExtremal (X := X)}

def claim_1 : Prop :=
  ∀ (X : Type u) (X' : Type v) [MetricSpace X] [MetricSpace X']
    (i : X → X'), (∀ x y : X, dist (i x) (i y) = dist x y) →
    (∃ h : paperHull (X := X) → paperHull (X := X'),
       (∀ f g : paperHull (X := X),
          paperSupDist (h f).val (h g).val = paperSupDist f.val g.val) ∧
       (∀ (f : paperHull (X := X)) (x : X), (h f).val (i x) = f.val x)) ∧
    (∀ (g : paperHull (X := X)) (f' : paperHull (X := X')),
       ∃ g' : paperHull (X := X'),
         (∀ x : X, g'.val (i x) = g.val x) ∧
         paperSupDist g'.val f'.val =
           sSup (Set.range (fun x : X => |g.val x - f'.val (i x)|)))

end Audit.A2824s10
