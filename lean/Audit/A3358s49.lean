import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s49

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

noncomputable def fitted {n m : ℕ} (X : Design n m) (w : V m) := linearCombination X univ w
noncomputable def advance {n : ℕ} (b : V n) (t : ℝ) (d : V n) : V n := b+scale t d
noncomputable def l1 {m : ℕ} (b : V m) : ℝ := ∑ j, |b j|
noncomputable def coefficientDirection {m : ℕ} (A : Indices m) (g : V m) : V m :=
  fun j => if j ∈ A then 1 * weights A g j else 0
noncomputable def crossingTime {m : ℕ} (b d : V m) (j : Fin m) : ℝ := -b j/d j
def crossesZero {m : ℕ} (b d : V m) (j : Fin m) (t : ℝ) : Prop :=
  d j ≠ 0 ∧ t = crossingTime b d j ∧ 0 < t
def firstCrossing {m : ℕ} (b d : V m) (j : Fin m) (t : ℝ) : Prop :=
  crossesZero b d j t ∧ ∀ i z, crossesZero b d i z → t ≤ z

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
noncomputable def drift {n m : ℕ} (T : Trace n m) (k : ℕ) :=
  coefficientDirection (T.activeSets k) (T.gramSolution k)

def positiveLasso {n m : ℕ} (X : Design n m) (y : V n) (t : ℝ) (b : V m) : Prop :=
  (∀ j, 0 ≤ b j) ∧ l1 b ≤ t ∧
    ∀ w, (∀ j, 0 ≤ w j) → l1 w ≤ t → squared (y-fitted X b) ≤ squared (y-fitted X w)
def positiveActive {m : ℕ} (c : V m) (A : Indices m) : Prop :=
  ∀ j, j ∈ A ↔ ∀ i, c i ≤ c j
def joining {n m : ℕ} (X : Design n m) (A : Indices m) (g c : V m) (C t : ℝ) : Prop :=
  0 < t ∧ ∃ j, j ∉ A ∧
    let den := gauge A g-dot (X j) (direction X A g)
    den ≠ 0 ∧ t = (C-c j)/den

def positiveRun {n m : ℕ} (X : Design n m) (y : V n) (T : Trace n m) : Prop :=
  T.beta 0 = 0 ∧ positiveActive (current X y T 0) (T.activeSets 0) ∧
  (∀ j, current X y T T.stages j ≤ 0) ∧
  ∀ k, k < T.stages →
    let c := current X y T k
    let A := T.activeSets k
    let d := drift T k
    let g := T.gramSolution k
    let t := T.stepLength k
    let C := T.maxCorr k
    let hit := joining X A g c C
    (0 < C ∧ (∀ j, c j ≤ C) ∧ (∀ j ∈ A, c j = C) ∧ gramEquation X A g) ∧
    0 < t ∧ T.beta (k+1) = advance (T.beta k) t d ∧
    ∃ gamma, ((hit gamma ∧ ∀ z, hit z → gamma ≤ z) ∨ ((∀ z, ¬hit z) ∧ gamma = C/gauge A g)) ∧
      ((t = gamma ∧ (∀ j z, crossesZero (T.beta k) d j z → gamma ≤ z) ∧
        positiveActive (current X y T (k+1)) (T.activeSets (k+1))) ∨
       (t < gamma ∧ ∃ j, firstCrossing (T.beta k) d j t ∧ T.activeSets (k+1) = A.erase j))

def along {n m : ℕ} (T : Trace n m) (b : V m) : Prop :=
  b = T.beta T.stages ∨ ∃ k, k < T.stages ∧ ∃ t ∈ Set.Icc (0:ℝ) (T.stepLength k),
    b = advance (T.beta k) t (drift T k)
def singleEntryExit {n m : ℕ} (X : Design n m) (y : V n) (T : Trace n m) : Prop :=
  (T.stages = 0 ∨ (T.activeSets 0).card = 1) ∧
    (∀ k, k < T.stages → let c := current X y T k
      (univ.filter (fun j => T.beta k j = 0 ∧ c j = T.maxCorr k)).card = 1) ∧
    (∀ k, k < T.stages →
      let E := (T.activeSets (k+1) \ T.activeSets k) ∪
        univ.filter (fun j => crossesZero (T.beta k) (drift T k) j (T.stepLength k))
      E.card ≤ 1)
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Design n m) (y : V n), standardized X → centered y →
    (∃ Q, positiveRun X y Q ∧ singleEntryExit X y Q) →
    ∃ T, positiveRun X y T ∧ singleEntryExit X y T ∧
      (∀ t : ℝ, 0 ≤ t → ∃ b, positiveLasso X y t b ∧ along T b) ∧
      ∀ b, along T b → positiveLasso X y (l1 b) b

end Audit.A3358s49
