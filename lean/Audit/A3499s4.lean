import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s4

def IsSuffix {α : Type*} (x y : List α) : Prop :=
  ∃ p : List α, y = p ++ x

def IsPrefix {α : Type*} (x y : List α) : Prop :=
  ∃ p : List α, y = x ++ p

def PaperS {α : Type*} (D : Set (List α)) (w : ℕ) : Set (List α) :=
  {s | ∃ d ∈ D, IsSuffix s d ∧ w < s.length}

noncomputable def PaperF {α : Type*} (S : Set (List α)) (x : List α) : List α := by
  classical
  exact if h : ∃ s ∈ S, IsPrefix s x then Classical.choose h else []

def claim_1 : Prop :=
  ∀ (α : Type*) [LinearOrder α] (w : ℕ) (D : Set (List α))
    (T : List α) (x x' : List α) (h d : α),
    (∀ a : α, h < a ∧ d < a) →
    let U : List α := h :: T ++ List.replicate w d
    let S : Set (List α) := PaperS D w
    IsSuffix x U →
    IsSuffix x' U →
    w < x.length →
    w < x'.length →
    (∀ y : List α, IsSuffix y U → w < y.length →
      ∃! s ∈ S, IsPrefix s y) →
    PaperF S x < PaperF S x' →
    x < x'

end Audit.A3499s4
