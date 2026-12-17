import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3225s93

def metricLaws {X : Type} (d : X → X → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z) ∧ (∀ x y, 0 ≤ d x y)

def controlled {X Y : Type} (d : X → X → ℝ) (e : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∃ l u : ℝ → ℝ, Monotone l ∧ Monotone u ∧
    (∀ t ≥ 0, 0 ≤ l t ∧ 0 ≤ u t) ∧ (∀ r, ∃ t ≥ 0, r ≤ l t) ∧
    (∀ x y, l (d x y) ≤ e (f x) (f y)) ∧ (∀ x y, e (f x) (f y) ≤ u (d x y))

def coarseMap {X Y : Type} (d : X → X → ℝ) (e : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∃ g : Y → X, controlled d e f ∧ controlled e d g ∧
    ∃ C : ℝ, 0 < C ∧ (∀ x, d x (g (f x)) ≤ C) ∧ (∀ y, e y (f (g y)) ≤ C)

def charts (X : Type) [TopologicalSpace X] : Prop :=
  ∃ n : ℕ, ∀ x : X, ∃ e : OpenPartialHomeomorph X (Fin n → ℝ), x ∈ e.source

def net {X : Type} (d : X → X → ℝ) (S : Set X) : Prop :=
  (∃ ε > 0, ∀ x y : S, x ≠ y → ε ≤ d x y) ∧
    (∃ R > 0, ∀ x : X, ∃ y : S, d x y < R)

def boundedCover {X : Type} (d : X → X → ℝ) : Prop :=
  ∃ r > 0, ∀ R > 0, ∃ N : ℕ, 0 < N ∧
    ∀ x : X, ∃ centers : Finset X, centers.card ≤ N ∧
      ∀ y, d x y < R → ∃ z ∈ centers, d z y < r

def boundedCounts {X : Type} (d : X → X → ℝ) (S : Set X) : Prop :=
  ∀ R > 0, ∃ N : ℕ, 0 < N ∧ ∀ x ∈ S,
    ∀ A : Finset X, (∀ y ∈ A, y ∈ S ∧ d x y < R) → A.card ≤ N

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (d : X → X → ℝ), metricLaws d →
    T2Space X → SecondCountableTopology X → charts X →
    Continuous (fun p : X × X => d p.1 p.2) →
    (∀ x r, 0 < r → IsCompact (closure {y | d x y < r})) →
    ∀ S : Set X, net d S →
      coarseMap (fun x y : S => d x y) d (fun x : S => x.val) ∧
      (∀ T : Set X, net d T → ∃ f : S → T,
        coarseMap (fun x y : S => d x y) (fun x y : T => d x y) f) ∧
      (boundedCover d → boundedCounts d S)

end Audit.A3225s93
