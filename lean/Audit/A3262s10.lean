import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s10

inductive Walk (V A : Type) (src tgt : A → V) : V → V → Type where
  | nil (x : V) : Walk V A src tgt x x
  | cons {x y z : V} (a : A) (hs : src a = x) (ht : tgt a = y)
      (p : Walk V A src tgt y z) : Walk V A src tgt x z

noncomputable def gradeA (A : Type) (C : Set A) (a : A) : ℤ := by
  classical
  exact if a ∈ C then 1 else 0

noncomputable def gradeWalk (V A : Type) (src tgt : A → V) (C : Set A) {x y : V} :
    Walk V A src tgt x y → ℤ
  | .nil _ => 0
  | .cons a _ _ p => gradeA A C a + gradeWalk V A src tgt C p

def containsWalk (V A : Type) (src tgt : A → V) {x y : V} (a : A) :
    Walk V A src tgt x y → Prop
  | .nil _ => False
  | .cons b _ _ p => b = a ∨ containsWalk V A src tgt a p

def Compatible (V A : Type) (src tgt : A → V) (C C' : Set A) : Prop :=
  ∀ (x : V) (p : Walk V A src tgt x x),
    gradeWalk V A src tgt C p = gradeWalk V A src tgt C' p

def EnoughCompatibles (V A : Type) (src tgt : A → V) (C : Set A) : Prop :=
  ∀ a : A, ∃ C' : Set A, Compatible V A src tgt C C' ∧ a ∈ C'

def SufficientlyCyclic (V A : Type) (src tgt : A → V) (C : Set A) : Prop :=
  ∀ a : A, ∃ (x : V) (p : Walk V A src tgt x x),
    containsWalk V A src tgt a p ∧ gradeWalk V A src tgt C p ≤ 1

def StrictSource (V A : Type) (src tgt : A → V) (C : Set A) (x : V) : Prop :=
  (∀ a : A, tgt a = x → a ∈ C) ∧ (∀ a : A, src a = x → a ∉ C)

def StrictSink (V A : Type) (src tgt : A → V) (C : Set A) (x : V) : Prop :=
  (∀ a : A, src a = x → a ∈ C) ∧ (∀ a : A, tgt a = x → a ∉ C)

def muPlus (V A : Type) (src tgt : A → V) (C : Set A) (x : V) : Set A :=
  {a | (a ∈ C ∧ tgt a ≠ x) ∨ src a = x}

def muMinus (V A : Type) (src tgt : A → V) (C : Set A) (x : V) : Set A :=
  {a | (a ∈ C ∧ src a ≠ x) ∨ tgt a = x}

inductive CutStar (V A : Type) (src tgt : A → V) : Set A → Set A → Prop where
  | refl (C : Set A) : CutStar V A src tgt C C
  | plus {C : Set A} {x : V} (h : StrictSource V A src tgt C x) :
      CutStar V A src tgt C (muPlus V A src tgt C x)
  | minus {C : Set A} {x : V} (h : StrictSink V A src tgt C x) :
      CutStar V A src tgt C (muMinus V A src tgt C x)
  | trans {B₁ B₂ B₃ : Set A} (h₁ : CutStar V A src tgt B₁ B₂)
      (h₂ : CutStar V A src tgt B₂ B₃) : CutStar V A src tgt B₁ B₃

def IsSlice (V A : Type) (src tgt : A → V) (C : Set A) (S : Set (V × ℤ)) : Prop :=
  (∀ x : V, ∃! l : ℤ, (x, l) ∈ S) ∧
  (∀ (a : A) (l : ℤ), (src a, l) ∈ S →
    (tgt a, l - gradeA A C a) ∈ S ∨ (tgt a, l - gradeA A C a + 1) ∈ S)

def SliceStrictSource (V A : Type) (src tgt : A → V) (C : Set A)
    (S : Set (V × ℤ)) (x : V × ℤ) : Prop :=
  x ∈ S ∧
  (∀ (a : A) (l : ℤ), tgt a = x.1 → l - gradeA A C a = x.2 →
    (src a, l) ∉ S) ∧
  (∀ a : A, src a = x.1 → (tgt a, x.2 - gradeA A C a) ∈ S)

def SliceStrictSink (V A : Type) (src tgt : A → V) (C : Set A)
    (S : Set (V × ℤ)) (x : V × ℤ) : Prop :=
  x ∈ S ∧
  (∀ a : A, src a = x.1 → (tgt a, x.2 - gradeA A C a) ∉ S) ∧
  (∀ (a : A) (l : ℤ), tgt a = x.1 → l - gradeA A C a = x.2 →
    (src a, l) ∈ S)

def muSlicePlus (V : Type) (S : Set (V × ℤ)) (x : V × ℤ) : Set (V × ℤ) :=
  {y | (y ∈ S ∧ y ≠ x) ∨ y = (x.1, x.2 - 1)}

def muSliceMinus (V : Type) (S : Set (V × ℤ)) (x : V × ℤ) : Set (V × ℤ) :=
  {y | (y ∈ S ∧ y ≠ x) ∨ y = (x.1, x.2 + 1)}

inductive SliceStar (V A : Type) (src tgt : A → V) (C : Set A) :
    Set (V × ℤ) → Set (V × ℤ) → Prop where
  | refl (S : Set (V × ℤ)) : SliceStar V A src tgt C S S
  | plus {S : Set (V × ℤ)} {x : V × ℤ}
      (h : SliceStrictSource V A src tgt C S x) :
      SliceStar V A src tgt C S (muSlicePlus V S x)
  | minus {S : Set (V × ℤ)} {x : V × ℤ}
      (h : SliceStrictSink V A src tgt C S x) :
      SliceStar V A src tgt C S (muSliceMinus V S x)
  | trans {S₁ S₂ S₃ : Set (V × ℤ)} (h₁ : SliceStar V A src tgt C S₁ S₂)
      (h₂ : SliceStar V A src tgt C S₂ S₃) : SliceStar V A src tgt C S₁ S₃

def claim_1 : Prop :=
  ∀ (V A : Type) (src tgt : A → V) (C : Set A),
    EnoughCompatibles V A src tgt C → SufficientlyCyclic V A src tgt C →
    ((∀ C₁ C₂ : Set A, Compatible V A src tgt C C₁ → Compatible V A src tgt C C₂ →
      CutStar V A src tgt C₁ C₂) ∧
    (∀ S T : Set (V × ℤ), IsSlice V A src tgt C S → IsSlice V A src tgt C T →
      SliceStar V A src tgt C S T))

end Audit.A3262s10
