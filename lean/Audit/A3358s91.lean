import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s91

open Finset MeasureTheory Filter Topology
open scoped BigOperators Classical
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Design (n m : ℕ) := Fin m → V n
abbrev Indices (m : ℕ) := Finset (Fin m)

noncomputable def dot {n : ℕ} (a b : V n) : ℝ := ∑ i, a i*b i
noncomputable def linearCombination {n m : ℕ} (X : Design n m) (A : Indices m) (w : V m) : V n :=
  fun i => ∑ j ∈ A, w j*X j i
noncomputable def scale {n : ℕ} (t : ℝ) (v : V n) : V n := fun i => t*v i
noncomputable def squared {n : ℕ} (v : V n) := dot v v
def centered {n : ℕ} (v : V n) : Prop := ∑ i, v i = 0
def independent {n m : ℕ} (X : Design n m) : Prop :=
  ∀ (A : Indices m) (w z : V m),
    linearCombination X A w = linearCombination X A z → ∀ j ∈ A, w j = z j
def standardized {n m : ℕ} (X : Design n m) : Prop :=
  0 < m ∧ (∀ j, centered (X j) ∧ squared (X j) = 1) ∧ independent X
noncomputable def correlations {n m : ℕ} (X : Design n m) (r : V n) : V m := fun j => dot (X j) r

def gramEquation {n m : ℕ} (X : Design n m) (A : Indices m) (g : V m) : Prop :=
  A.Nonempty ∧ ∀ j ∈ A, dot (X j) (linearCombination X A g) = 1
noncomputable def gauge {m : ℕ} (A : Indices m) (g : V m) : ℝ := (Real.sqrt (∑ j ∈ A, g j))⁻¹
noncomputable def weights {m : ℕ} (A : Indices m) (g : V m) : V m := scale (gauge A g) g
noncomputable def direction {n m : ℕ} (X : Design n m) (A : Indices m) (g : V m) :=
  linearCombination X A (weights A g)

def maximum {m : ℕ} (c : V m) (C : ℝ) : Prop := (∀ j, |c j| ≤ C) ∧ ∃ j, |c j| = C
def inSpan {n m : ℕ} (X : Design n m) (A : Indices m) (u : V n) : Prop :=
  ∃ w, u = linearCombination X A w
def inCone {n m : ℕ} (X : Design n m) (A : Indices m) (u : V n) : Prop :=
  ∃ w, (∀ j ∈ A, 0 ≤ w j) ∧ u = linearCombination X A w
def nearest {n m : ℕ} (X : Design n m) (A : Indices m) (u z : V n) : Prop :=
  inCone X A z ∧ ∀ v, inCone X A v → squared (u-z) ≤ squared (u-v)
def projectedFace {n m : ℕ} (X : Design n m) (A B : Indices m) (g p : V m) : Prop :=
  (∀ j ∈ A, 0 ≤ p j) ∧ B = A.filter (fun j => 0 < p j) ∧
    nearest X A (direction X A g) (linearCombination X A p)
def maximalSigned {n m : ℕ} (X : Design n m) (r : V n) (A : Indices m) (C : ℝ) : Prop :=
  0 < C ∧ (∀ j ∈ A, dot (X j) r = C) ∧ ∀ j, j ∉ A → |dot (X j) r| < C
def maxCorrOnRay {n m : ℕ} (X : Design n m) (r u : V n) (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → maximum (correlations X (r-scale t u)) (f t)
def minimumAbsolute {n m : ℕ} (X : Design n m) (A : Indices m) (u : V n) (s : ℝ) : Prop :=
  (∀ j ∈ A, s ≤ |dot (X j) u|) ∧ ∃ j ∈ A, s = |dot (X j) u|
noncomputable def rightDerivative (f : ℝ → ℝ) := derivWithin f (Set.Ici 0) 0

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Design n m) (r : V n) (A B : Indices m) (C : ℝ) (g q p : V m),
    standardized X → maximalSigned X r A C →
    gramEquation X A g ∧ gramEquation X B q → projectedFace X A B g p →
    minimumAbsolute X A (direction X B q) (gauge B q) ∧
    (∀ u s, inSpan X A u → squared u = 1 → minimumAbsolute X A u s → s ≤ gauge B q) ∧
    ∀ a b, maxCorrOnRay X r (direction X A g) a → maxCorrOnRay X r (direction X B q) b →
      -rightDerivative b = gauge B q ∧
      (∀ u f, inSpan X A u → squared u = 1 → maxCorrOnRay X r u f → -rightDerivative f ≤ -rightDerivative b) ∧
      rightDerivative a/rightDerivative b = gauge A g/gauge B q

end Audit.A3358s91
