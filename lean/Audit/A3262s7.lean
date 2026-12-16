import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3262s7

noncomputable def zTarget {V A : Type} (e : A → V) (C : Set A) (al : A × ℤ) : V × ℤ :=
  @ite (V × ℤ) (al.1 ∈ C) (Classical.propDecidable _) (e al.1, al.2 - 1) (e al.1, al.2)

def zSource {V A : Type} (s : A → V) (al : A × ℤ) : V × ℤ := (s al.1, al.2)

def piV {V : Type} (xl : V × ℤ) : V := xl.1

def piA {A : Type} (al : A × ℤ) : A := al.1

def tauV {V : Type} (xl : V × ℤ) : V × ℤ := (xl.1, xl.2 + 1)

def tauA {A : Type} (al : A × ℤ) : A × ℤ := (al.1, al.2 + 1)

def quiverConnected {V A : Type} (s e : A → V) : Prop :=
  ∀ x y : V, Relation.EqvGen (fun u v => ∃ a : A, s a = u ∧ e a = v) x y

def isSlice {V A : Type} (s e : A → V) (C : Set A) (S0 : Set (V × ℤ)) : Prop :=
  (∀ x : V, ∃! l : ℤ, (x, l) ∈ S0) ∧
  (∀ al : A × ℤ, zSource s al ∈ S0 →
    zTarget e C al ∈ S0 ∨ tauV (zTarget e C al) ∈ S0)

def sliceArrows {V A : Type} (s e : A → V) (C : Set A) (S0 : Set (V × ℤ)) : Set (A × ℤ) :=
  {al | zSource s al ∈ S0 ∧ zTarget e C al ∈ S0}

def cutOfSlice {V A : Type} (s e : A → V) (C : Set A) (S0 : Set (V × ℤ)) : Set A :=
  {a | ¬ ∃ al : A × ℤ, piA al = a ∧ al ∈ sliceArrows s e C S0}

def strictSourceCut {V A : Type} (s e : A → V) (C : Set A) (x : V) : Prop :=
  (∀ a : A, e a = x → a ∈ C) ∧ (∀ a : A, s a = x → a ∉ C)

def strictSinkCut {V A : Type} (s e : A → V) (C : Set A) (x : V) : Prop :=
  (∀ a : A, s a = x → a ∈ C) ∧ (∀ a : A, e a = x → a ∉ C)

def cutMutPlus {V A : Type} (s e : A → V) (C : Set A) (x : V) : Set A :=
  {a | (a ∈ C ∧ e a ≠ x) ∨ s a = x}

def cutMutMinus {V A : Type} (s e : A → V) (C : Set A) (x : V) : Set A :=
  {a | (a ∈ C ∧ s a ≠ x) ∨ e a = x}

def strictSourceSlice {V A : Type} (s e : A → V) (C : Set A) (S0 : Set (V × ℤ))
    (xl : V × ℤ) : Prop :=
  (∀ al : A × ℤ, zTarget e C al = xl → al ∉ sliceArrows s e C S0) ∧
  (∀ al : A × ℤ, zSource s al = xl → al ∈ sliceArrows s e C S0)

def strictSinkSlice {V A : Type} (s e : A → V) (C : Set A) (S0 : Set (V × ℤ))
    (xl : V × ℤ) : Prop :=
  (∀ al : A × ℤ, zSource s al = xl → al ∉ sliceArrows s e C S0) ∧
  (∀ al : A × ℤ, zTarget e C al = xl → al ∈ sliceArrows s e C S0)

def sliceMutPlus {V : Type} (S0 : Set (V × ℤ)) (xl : V × ℤ) : Set (V × ℤ) :=
  {yl | (yl ∈ S0 ∧ yl ≠ xl) ∨ tauV yl = xl}

def sliceMutMinus {V : Type} (S0 : Set (V × ℤ)) (xl : V × ℤ) : Set (V × ℤ) :=
  {yl | (yl ∈ S0 ∧ yl ≠ xl) ∨ yl = tauV xl}

def claim_1 : Prop :=
  ∀ (V A : Type) (s e : A → V) (C : Set A),
    quiverConnected s e →
    ∀ (S0 : Set (V × ℤ)), isSlice s e C S0 →
    ∀ xl : V × ℤ, xl ∈ S0 →
      (strictSourceSlice s e C S0 xl ↔ strictSourceCut s e (cutOfSlice s e C S0) (piV xl)) ∧
      (strictSinkSlice s e C S0 xl ↔ strictSinkCut s e (cutOfSlice s e C S0) (piV xl)) ∧
      (strictSourceSlice s e C S0 xl →
        cutMutPlus s e (cutOfSlice s e C S0) (piV xl)
          = cutOfSlice s e C (sliceMutPlus S0 xl)) ∧
      (strictSinkSlice s e C S0 xl →
        cutMutMinus s e (cutOfSlice s e C S0) (piV xl)
          = cutOfSlice s e C (sliceMutMinus S0 xl))

end Audit.A3262s7
