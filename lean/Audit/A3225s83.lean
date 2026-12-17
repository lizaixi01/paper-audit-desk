import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3225s83

def metricLaws {X : Type} (d : X → X → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z) ∧ (∀ x y, 0 ≤ d x y)

def covers {X : Type} (U : Bool → Set (Set X)) (Z : Set X) : Prop :=
  ⋃₀ (U false ∪ U true) = Z

def separated {X : Type} (d : X → X → ℝ) (r : ℝ) (U : Set (Set X)) : Prop :=
  U.Pairwise fun A B => ∀ x ∈ A, ∀ y ∈ B, r ≤ d x y

def splitsOver {X : Type} (d : X → X → ℝ) (r : ℝ) (F H : Set (Set X)) : Prop :=
  ∀ Z ∈ F, ∃ U : Bool → Set (Set X),
    covers U Z ∧ (∀ i, separated d r (U i)) ∧
    ∀ i, ∀ A ∈ U i, ∃ B ∈ H, ∃ e : A ≃ B, ∀ x y : A, d x y = d (e x) (e y)

inductive Complexity {X : Type} (d : X → X → ℝ) : Ordinal.{0} → Set (Set X) → Prop
  | bounded {F} : F.Countable →
      (∃ b : ℝ, ∀ W ∈ F, ∀ x ∈ W, ∀ y ∈ W, d x y ≤ b) → Complexity d 0 F
  | decompose {F a} : F.Countable → 0 < a →
      ∀ (β : {r : ℝ // 0 < r} → Ordinal.{0}) (H : {r : ℝ // 0 < r} → Set (Set X)),
        (∀ r, β r < a ∧ splitsOver d r.val F (H r)) →
        (∀ r, Complexity d (β r) (H r)) → Complexity d a F

def oneDimensionalCover {X : Type} (d : X → X → ℝ) (r : ℝ) : Prop :=
  ∃ (b : ℝ) (U : Bool → Set (Set X)),
    covers U Set.univ ∧ (∀ i, separated d r (U i)) ∧
    ∀ i, ∀ A ∈ U i, ∀ x ∈ A, ∀ y ∈ A, d x y ≤ b

noncomputable def productAt {X : Type} (d : X → X → ℝ) (o x y : X) : ℝ :=
  (d o x + d o y - d x y) / 2

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (X : Type) (d : X → X → ℝ) (o : X), metricLaws d →
    (∀ x y z, min (productAt d o x y) (productAt d o y z) ≤ productAt d o x z) →
    (∀ r > 0, oneDimensionalCover d r) ∧ ∃ a : Ordinal.{0}, Complexity d a {Set.univ}

end Audit.A3225s83
