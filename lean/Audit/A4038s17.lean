import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4038s17

open Finset MeasureTheory Filter Topology
open scoped BigOperators Classical
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Design (n m : ℕ) := Fin m → V n
abbrev Indices (m : ℕ) := Finset (Fin m)

noncomputable def dot {n : ℕ} (a b : V n) : ℝ := ∑ i, a i*b i
noncomputable def linearCombination {n m : ℕ} (X : Design n m) (A : Indices m) (w : V m) : V n :=
  fun i => ∑ j ∈ A, w j*X j i
noncomputable def fitted {n m : ℕ} (X : Design n m) (w : V m) := linearCombination X univ w
noncomputable def scale {n : ℕ} (t : ℝ) (v : V n) : V n := fun i => t*v i
noncomputable def advance {n : ℕ} (b : V n) (t : ℝ) (d : V n) : V n := b+scale t d
noncomputable def squared {n : ℕ} (v : V n) := dot v v

def centered {n : ℕ} (v : V n) : Prop := ∑ i, v i = 0
def independent {n m : ℕ} (X : Design n m) : Prop :=
  ∀ (A : Indices m) (w z : V m),
    linearCombination X A w = linearCombination X A z → ∀ j ∈ A, w j = z j
def standardized {n m : ℕ} (X : Design n m) : Prop :=
  0 < m ∧ (∀ j, centered (X j) ∧ squared (X j) = 1) ∧ independent X

noncomputable def sign (t : ℝ) : ℝ := if t < 0 then -1 else if 0 < t then 1 else 0
noncomputable def signs {m : ℕ} (c : V m) : V m := fun j => sign (c j)
noncomputable def signed {n m : ℕ} (X : Design n m) (s : V m) : Design n m :=
  fun j => scale (s j) (X j)
noncomputable def correlations {n m : ℕ} (X : Design n m) (r : V n) : V m := fun j => dot (X j) r
def maximum {m : ℕ} (c : V m) (C : ℝ) : Prop := (∀ j, |c j| ≤ C) ∧ ∃ j, |c j| = C
noncomputable def active {m : ℕ} (c : V m) (C : ℝ) : Indices m :=
  univ.filter (fun j => |c j| = C)

def gramEquation {n m : ℕ} (X : Design n m) (A : Indices m) (g : V m) : Prop :=
  A.Nonempty ∧ ∀ j ∈ A, dot (X j) (linearCombination X A g) = 1
noncomputable def gauge {m : ℕ} (A : Indices m) (g : V m) : ℝ := (Real.sqrt (∑ j ∈ A, g j))⁻¹
noncomputable def weights {m : ℕ} (A : Indices m) (g : V m) : V m := scale (gauge A g) g
noncomputable def direction {n m : ℕ} (X : Design n m) (A : Indices m) (g : V m) :=
  linearCombination X A (weights A g)
noncomputable def coefficientDirection {m : ℕ} (s : V m) (A : Indices m) (g : V m) : V m :=
  fun j => if j ∈ A then s j * weights A g j else 0
def eligibleStep {n m : ℕ} (X : Design n m) (c : V m) (A : Indices m) (C : ℝ)
    (g : V m) (i : Fin m) (t : ℝ) : Prop :=
  i ∉ A ∧ 0 < t ∧ ∃ s : ℝ, |s| = 1 ∧
    let den := gauge A g - s*dot (X i) (direction (signed X (signs c)) A g)
    den ≠ 0 ∧ t = (C-s*c i)/den
def nextStep {n m : ℕ} (X : Design n m) (c : V m) (A : Indices m) (C : ℝ)
    (g : V m) (t : ℝ) : Prop :=
  ((∃ i, eligibleStep X c A C g i t) ∧ ∀ j z, eligibleStep X c A C g j z → t ≤ z) ∨
  ((∀ i z, ¬eligibleStep X c A C g i z) ∧ t = C/gauge A g)

structure Trace (n m : ℕ) where
  stages : ℕ
  beta : ℕ → V m
  activeSets : ℕ → Indices m
  workingSets : ℕ → Indices m
  maxCorr : ℕ → ℝ
  gramSolution : ℕ → V m
  stepLength : ℕ → ℝ

noncomputable def current {n m : ℕ} (X : Design n m) (y : V n) (T : Trace n m) (k : ℕ) :=
  correlations X (y-fitted X (T.beta k))
noncomputable def drift {n m : ℕ} (X : Design n m) (y : V n) (T : Trace n m) (k : ℕ) :=
  coefficientDirection (signs (current X y T k)) (T.workingSets k) (T.gramSolution k)

def ordinaryRun {n m : ℕ} (X : Design n m) (y : V n) (T : Trace n m) : Prop :=
  (T.beta 0 = 0 ∧ (∃ C, maximum (current X y T 0) C ∧ T.activeSets 0 = active (current X y T 0) C) ∧
    ∀ k, k < T.stages →
      let c := current X y T k
      let A := T.activeSets k
      let B := T.workingSets k
      let g := T.gramSolution k
      let gamma := T.stepLength k
      let C := T.maxCorr k
      (0 < C ∧ maximum c C ∧ A ⊆ active c C ∧
        gramEquation (signed X (signs c)) B g ∧ B = A) ∧
      (0 < gamma ∧ T.beta (k+1) = advance (T.beta k) gamma (drift X y T k) ∧
        nextStep X c B C g gamma ∧
        ∃ M, maximum (current X y T (k+1)) M ∧ T.activeSets (k+1) = active (current X y T (k+1)) M)) ∧
    (∀ j, correlations X (y-fitted X (T.beta T.stages)) j = 0)

noncomputable def stepIndex {n m : ℕ} (T : Trace n m) (k : ℕ) : ℕ :=
  ((range T.stages).filter (fun i => (T.activeSets i).card ≤ k)).card
noncomputable def entrySet {n m : ℕ} (P : V n → Trace n m) (k : ℕ) (y : V n) : Indices m :=
  if k = 0 then ∅ else (P y).activeSets (stepIndex (P y) (k-1))
noncomputable def estimate {n m : ℕ} (X : Design n m) (P : V n → Trace n m)
    (k : ℕ) (y : V n) := fitted X ((P y).beta (stepIndex (P y) k))
def locallyFixed {n m : ℕ} (f : V n → Indices m) (y : V n) : Prop := ∀ᶠ t in 𝓝 y, f t = f y
def locallyLinear {n : ℕ} (f : V n → V n) (y : V n) : Prop :=
  ∃ L : V n →ₗ[ℝ] V n, ∀ᶠ t in 𝓝 y, f t = L t
def fullOpen {n : ℕ} (G : Set (V n)) : Prop :=
  IsOpen G ∧ ∀ᵐ y ∂(volume : Measure (V n)), y ∈ G

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Design n m), standardized X →
    ∃ G : ℕ → Set (V n), ∃ P : V n → Trace n m,
    ∀ k ≤ m, fullOpen (G k) ∧ (∀ i ≤ k, G k ⊆ G i) ∧
      ∀ y ∈ G k, ordinaryRun X y (P y) ∧
        locallyFixed (entrySet P k) y ∧ locallyFixed (entrySet P (k+1)) y ∧
        ((entrySet P k y \ entrySet P (k+1) y) ∪
          (entrySet P (k+1) y \ entrySet P k y)).card = 1 ∧
        locallyLinear (estimate X P k) y

end Audit.A4038s17
