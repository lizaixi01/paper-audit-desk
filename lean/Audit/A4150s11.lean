import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4150s11

open Classical

abbrev Seg (L : Type*) [Lattice L] (a b : L) := {x : L // a ≤ x ∧ x ≤ b}

def segTop {L : Type*} [Lattice L] {a b : L} (hab : a ≤ b) : Seg L a b :=
  ⟨b, hab, le_rfl⟩

def ACM (L : Type*) [Lattice L] (a b : L) (hab : a ≤ b)
    (T : Seg L a b → Seg L a b → Seg L a b) : Prop :=
  (∀ x y, T x y = T y x) ∧
  (∀ x y z, T (T x y) z = T x (T y z)) ∧
  (∀ x y z, x.1 ≤ y.1 → (T x z).1 ≤ (T y z).1)

def TnSeg (L : Type*) [Lattice L] (a b : L) (hab : a ≤ b)
    (T : Seg L a b → Seg L a b → Seg L a b) : Prop :=
  ACM L a b hab T ∧ (∀ x, T (segTop hab) x = x)

noncomputable def eyOp {L : Type*} [Lattice L] [BoundedOrder L] (a : L)
    (T1 : Seg L a ⊤ → Seg L a ⊤ → Seg L a ⊤)
    (T2 : Seg L ⊥ a → Seg L ⊥ a → Seg L ⊥ a) (x y : L) : L :=
  if h1 : a ≤ x ∧ x < ⊤ ∧ a ≤ y ∧ y < ⊤ then
    (T1 ⟨x, h1.1, le_top⟩ ⟨y, h1.2.2.1, le_top⟩).1
  else if h2 : x < a ∧ y < a then
    (T2 ⟨x, bot_le, le_of_lt h2.1⟩ ⟨y, bot_le, le_of_lt h2.2⟩).1
  else if (x < a ∧ a ≤ y ∧ y < ⊤) ∨ (a ≤ x ∧ x < ⊤ ∧ y < a) ∨ y = ⊤ ∨ x = ⊤ then
    x ⊓ y
  else
    (T2 ⟨x ⊓ a, bot_le, inf_le_right⟩ ⟨y ⊓ a, bot_le, inf_le_right⟩).1

def TnL (L : Type*) [Lattice L] [BoundedOrder L] (T : L → L → L) : Prop :=
  (∀ x y, T x y = T y x) ∧
  (∀ x y z, T (T x y) z = T x (T y z)) ∧
  (∀ x y z, x ≤ y → T x z ≤ T y z) ∧
  (∀ x, T ⊤ x = x)

def claim_1 : Prop :=
  ∀ (L : Type*) [Lattice L] [BoundedOrder L] (a : L),
    a ≠ ⊥ → a ≠ ⊤ →
    ∀ (T1 : Seg L a ⊤ → Seg L a ⊤ → Seg L a ⊤)
      (T2 : Seg L ⊥ a → Seg L ⊥ a → Seg L ⊥ a),
      ACM L a ⊤ le_top T1 → ACM L ⊥ a bot_le T2 →
      TnL L (eyOp a T1 T2)

end Audit.A4150s11
