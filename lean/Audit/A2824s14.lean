import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s14

def deltaSet {X : Type*} [MetricSpace X] (f : X → ℝ) : Prop :=
  ∀ x y : X, dist x y ≤ f x + f y

def activePairs {X : Type*} [MetricSpace X] (f : X → ℝ) : Set (Sym2 X) :=
  {p | ∃ x y : X, p = s(x, y) ∧ f x + f y = dist x y}

def extremalSet {X : Type*} [MetricSpace X] : Set (X → ℝ) :=
  {f | deltaSet f ∧ ∀ x : X, ∃ y : X, s(x, y) ∈ activePairs f}

def admissibleSets {X : Type*} [MetricSpace X] : Set (Set (Sym2 X)) :=
  {A | ∃ f ∈ extremalSet (X := X), activePairs f = A}

def polytopeSet {X : Type*} [MetricSpace X] (A : Set (Sym2 X)) : Set (X → ℝ) :=
  {g | g ∈ extremalSet (X := X) ∧ A ⊆ activePairs g}

def coveredBy {X : Type*} (A : Set (Sym2 X)) : Prop :=
  ∀ x : X, ∃ y : X, s(x, y) ∈ A

def claim_1 {X : Type*} [MetricSpace X] : Prop :=
  (∀ f₀ f₁ : X → ℝ, f₀ ∈ extremalSet (X := X) →
    f₁ ∈ extremalSet (X := X) → ∀ lam : ℝ, 0 < lam → lam < 1 →
      deltaSet (fun x => (1 - lam) * f₀ x + lam * f₁ x) ∧
      activePairs (fun x => (1 - lam) * f₀ x + lam * f₁ x) =
        activePairs f₀ ∩ activePairs f₁ ∧
      ((fun x => (1 - lam) * f₀ x + lam * f₁ x) ∈ extremalSet (X := X) ↔
        coveredBy (activePairs f₀ ∩ activePairs f₁))) ∧
  (∀ A₀ A₁ : Set (Sym2 X), A₀ ∈ admissibleSets (X := X) →
    A₁ ∈ admissibleSets (X := X) →
    (((∃ A : Set (Sym2 X), A ∈ admissibleSets (X := X) ∧
        polytopeSet A₀ ∪ polytopeSet A₁ ⊆ polytopeSet A) ↔
      coveredBy (A₀ ∩ A₁)) ∧
     (A₀ ∩ A₁ ∈ admissibleSets (X := X) ↔ coveredBy (A₀ ∩ A₁))) ∧
    (coveredBy (A₀ ∩ A₁) →
      polytopeSet A₀ ∪ polytopeSet A₁ ⊆ polytopeSet (A₀ ∩ A₁) ∧
      ∀ A : Set (Sym2 X), A ∈ admissibleSets (X := X) →
        polytopeSet A₀ ∪ polytopeSet A₁ ⊆ polytopeSet A →
        polytopeSet (A₀ ∩ A₁) ⊆ polytopeSet A))

end Audit.A2824s14
