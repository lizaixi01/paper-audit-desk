import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2900s1

open Metric Set

/-- A map is (K,K)-coarsely Lipschitz if for all x,y we have
d(f x, f y) is at most K * d(x,y) + K. -/
def CoarselyLipschitz {n : ℕ} (K : ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin n), dist (f x) (f y) ≤ K * dist x y + K

/-- A set is bounded if it is contained in a ball around the origin. -/
def BoundedSet {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ R : ℝ, s ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R

/-- A map is proper if the preimage of every ball is bounded. -/
def ProperMap {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ R : ℝ, BoundedSet (f ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)

/-- The Hausdorff distance between the image of f and the whole space is at most C. -/
def HausdorffCloseToAll {n : ℕ} (C : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  Metric.hausdorffDist (Set.range f) (univ : Set (EuclideanSpace ℝ (Fin n))) ≤ C

def claim_1 : Prop :=
  ∀ (K : ℝ) (n : ℕ), 1 ≤ K → 1 ≤ n →
    ∃ C : ℝ, ∀ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      CoarselyLipschitz K f → ProperMap f → HausdorffCloseToAll C f

end Audit.A2900s1
