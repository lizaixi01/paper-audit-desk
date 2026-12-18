import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s14

open Finset Filter Topology
open scoped BigOperators Classical
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Design (n m : ℕ) := Fin m → V n

noncomputable def dot {n : ℕ} (a b : V n) : ℝ := ∑ i, a i*b i
noncomputable def squared {n : ℕ} (v : V n) := dot v v
noncomputable def fitted {n m : ℕ} (X : Design n m) (b : V m) : V n := fun i => ∑ j, b j*X j i
noncomputable def rss {n : ℕ} (y mu : V n) : ℝ := squared (y-mu)
noncomputable def l1 {m : ℕ} (b : V m) : ℝ := ∑ j, |b j|
noncomputable def corr {n m : ℕ} (X : Design n m) (y mu : V n) : V m := fun j => dot (X j) (y-mu)
noncomputable def step {n : ℕ} (b : V n) (t : ℝ) (d : V n) : V n := fun i => b i+t*d i
noncomputable def scaled {n : ℕ} (t : ℝ) (d : V n) : V n := fun i => t*d i
noncomputable def sign (a : ℝ) : ℝ := if a > 0 then 1 else if a < 0 then -1 else 0
def centered {n : ℕ} (v : V n) := (∑ i, v i) = 0
def standardized {n m : ℕ} (X : Design n m) : Prop :=
  (∀ j, centered (X j) ∧ squared (X j) = 1) ∧ (∀ b, fitted X b = 0 → b = 0)

def lasso {n m : ℕ} (X : Design n m) (y : V n) (t : ℝ) (b : V m) : Prop :=
  l1 b ≤ t ∧ ∀ w, l1 w ≤ t → rss y (fitted X b) ≤ rss y (fitted X w)
def leastSquares {n m : ℕ} (X : Design n m) (y : V n) (I : Finset (Fin m)) (w : V m) : Prop :=
  (∀ j, j ∉ I → w j = 0) ∧ ∀ j ∈ I, corr X y (fitted X w) j = 0
def activeArc {n m : ℕ} (X : Design n m) (y : V n) (path : ℝ → V m)
    (I : Finset (Fin m)) (L R : ℝ) : Prop :=
  standardized X ∧ centered y ∧ 0 ≤ L ∧ L < R ∧
  (∃ w, leastSquares X y univ w ∧ R ≤ l1 w) ∧
  (∀ t ∈ Set.Ico L R, lasso X y t (path t)) ∧
  ∀ t ∈ Set.Ioo L R, ∀ j, j ∈ I ↔ path t j ≠ 0

def leftKnot {n m : ℕ} (X : Design n m) (y : V n) (path : ℝ → V m)
    (I : Finset (Fin m)) (L R : ℝ) : Prop :=
  activeArc X y path I L R ∧ (L = 0 ∨ ¬∃ r : ℝ, r < L ∧ ∃ b, activeArc X y b I r R)
def maxCorrelation {m : ℕ} (c : V m) (C : ℝ) : Prop :=
  (∀ j, |c j| ≤ C) ∧ ∃ j, |c j| = C

noncomputable def slopeT {m : ℕ} (b d : V m) : ℝ :=
  ∑ j, if b j = 0 then |d j| else sign (b j)*d j
noncomputable def slopeS {n m : ℕ} (X : Design n m) (y : V n) (b d : V m) : ℝ :=
  -2*dot (corr X y (fitted X b)) d

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Design n m) (y : V n) (path : ℝ → V m)
    (I : Finset (Fin m)) (L R C : ℝ) (d : V m),
    leftKnot X y path I L R → maxCorrelation (corr X y (fitted X (path L))) C →
    let D := slopeT (path L) d
    let v := -slopeS X y (path L) d / D
    D ≠ 0 → v ≤ 2*C ∧ (v = 2*C →
      (∀ j, path L j = 0 → |corr X y (fitted X (path L)) j| ≠ C → d j = 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ gamma ∈ Set.Ioo (0:ℝ) δ,
        let w := step (path L) gamma d
        let deltaT := l1 w - l1 (path L)
        rss y (fitted X w) - rss y (fitted X (path L)) =
          -2*C*deltaT + squared (scaled D⁻¹ (fitted X d))*deltaT^2)

end Audit.A3271s14
