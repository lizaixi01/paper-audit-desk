import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4150s10

open Classical

abbrev Seg (L : Type*) [Lattice L] (a b : L) := {x : L // a ≤ x ∧ x ≤ b}

def segTop {L : Type*} [Lattice L] {a b : L} (hab : a ≤ b) : Seg L a b :=
  ⟨b, hab, le_rfl⟩

def Incomp {L : Type*} [Lattice L] (a x : L) : Prop := ¬ x ≤ a ∧ ¬ a ≤ x

def TnSeg (L : Type*) [Lattice L] (a b : L) (hab : a ≤ b)
    (T : Seg L a b → Seg L a b → Seg L a b) : Prop :=
  (∀ x y, T x y = T y x) ∧
  (∀ x y z, T (T x y) z = T x (T y z)) ∧
  (∀ x y z, x.1 ≤ y.1 → (T x z).1 ≤ (T y z).1) ∧
  (∀ x, T (segTop hab) x = x)

noncomputable def cor2Op {L : Type*} [Lattice L] [BoundedOrder L] (a : L)
    (T1 : Seg L a ⊤ → Seg L a ⊤ → Seg L a ⊤) (x y : L) : L :=
  if x = ⊤ ∨ y = ⊤ then x ⊓ y
  else if (x < a ∧ y < a) ∨ (x < a ∧ Incomp a y) ∨ (Incomp a x ∧ y < a) ∨ (Incomp a x ∧ Incomp a y) then ⊥
  else if h : a ≤ x ∧ x < ⊤ ∧ a ≤ y ∧ y < ⊤ then
    (T1 ⟨x, h.1, le_top⟩ ⟨y, h.2.2.1, le_top⟩).1
  else x ⊓ y ⊓ a

def TnL (L : Type*) [Lattice L] [BoundedOrder L] (T : L → L → L) : Prop :=
  (∀ x y, T x y = T y x) ∧
  (∀ x y z, T (T x y) z = T x (T y z)) ∧
  (∀ x y z, x ≤ y → T x z ≤ T y z) ∧
  (∀ x, T ⊤ x = x)

def claim_1 : Prop :=
  ∀ (L : Type*) [Lattice L] [BoundedOrder L] (a : L),
    a ≠ ⊥ → a ≠ ⊤ →
    ∀ (T1 : Seg L a ⊤ → Seg L a ⊤ → Seg L a ⊤),
      TnSeg L a ⊤ le_top T1 → TnL L (cor2Op a T1)

end Audit.A4150s10
