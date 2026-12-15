import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s2

universe u

variable {α : Type u} [LinearOrder α]

def Chr (α : Type u) : Type u := α ⊕ Bool

def chrLt {α : Type u} [LinearOrder α] : Chr α → Chr α → Prop
  | Sum.inl a, Sum.inl b => a < b
  | Sum.inr a, Sum.inr b => a = false ∧ b = true
  | Sum.inr _, Sum.inl _ => True
  | Sum.inl _, Sum.inr _ => False

def lexPrec {τ : Type u} (lt : τ → τ → Prop) : List τ → List τ → Prop
  | [], _ :: _ => True
  | [], [] => False
  | _ :: _, [] => False
  | a :: as, b :: bs => lt a b ∨ (a = b ∧ lexPrec lt as bs)

def strPrec {α : Type u} [LinearOrder α] (s s' : List (Chr α)) : Prop :=
  lexPrec chrLt s s'

def IsSubstring {τ : Type u} (d u : List τ) : Prop := ∃ p q, p ++ d ++ q = u

def IsProperPrefix {τ : Type u} (p d : List τ) : Prop := ∃ r, r ≠ [] ∧ p ++ r = d

def IsProperSuffix {τ : Type u} (s d : List τ) : Prop := ∃ p, p ≠ [] ∧ p ++ s = d

def fullText (T : List α) (w : ℕ) : List (Chr α) :=
  [Sum.inr false] ++ List.map Sum.inl T ++ List.replicate w (Sum.inr true)

def Eprime (E : List (List α)) (w : ℕ) : List (List (Chr α)) :=
  List.map (List.map Sum.inl) E ++ [[Sum.inr false], List.replicate w (Sum.inr true)]

def inD (T : List α) (E : List (List α)) (w : ℕ) (d : List (Chr α)) : Prop :=
  IsSubstring d (fullText T w) ∧
    (∃! p, p ∈ Eprime E w ∧ IsProperPrefix p d) ∧
    (∃! s, s ∈ Eprime E w ∧ IsProperSuffix s d) ∧
    (∀ z, z ∈ Eprime E w → IsSubstring z d →
      IsProperPrefix z d ∨ IsProperSuffix z d)

def inS (T : List α) (E : List (List α)) (w : ℕ) (s : List (Chr α)) : Prop :=
  ∃ d, inD T E w d ∧ ∃ p, p ++ s = d ∧ w < s.length

def claim_1 : Prop :=
  ∀ {α : Type u} [LinearOrder α] (T : List α) (E : List (List α)) (w : ℕ),
    1 ≤ w →
    (∀ e, e ∈ E → e.length = w) →
    ∀ s s' : List (Chr α),
      inS T E w s →
      inS T E w s' →
      strPrec s s' →
      ∀ x x' : List (Chr α), strPrec (s ++ x) (s' ++ x')

end Audit.A3499s2
