import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4150s18

open Classical

abbrev Seg (L : Type*) [Lattice L] (a b : L) := {x : L // a ≤ x ∧ x ≤ b}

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

def Incomp {L : Type*} [Lattice L] (a x : L) : Prop := ¬ x ≤ a ∧ ¬ a ≤ x

def InZ {L : Type*} [Lattice L] (a x : L) : Prop :=
  ∃ z : L, Incomp a z ∧ x = z ⊓ a

def B1mem {L : Type*} [Lattice L] [BoundedOrder L] (x y : L) : Prop := x = ⊤ ∨ y = ⊤

def B2mem {L : Type*} [Lattice L] (a x y : L) : Prop :=
  (x = a ∧ ¬ InZ a y) ∨ (y = a ∧ ¬ InZ a x)

def claim_1 : Prop :=
  ∀ (L : Type*) [Lattice L] [BoundedOrder L] (a : L),
    a ≠ ⊥ → a ≠ ⊤ →
    ∀ (T1 : Seg L a ⊤ → Seg L a ⊤ → Seg L a ⊤)
      (T2 : Seg L ⊥ a → Seg L ⊥ a → Seg L ⊥ a),
      (∀ x y, T1 x y = T1 y x) → (∀ x y, T2 x y = T2 y x) →
      (∀ x y, (T1 x y).1 ≤ x.1 ⊓ y.1) → (∀ x y, (T2 x y).1 ≤ x.1 ⊓ y.1) →
      (∀ x y z w : Seg L a ⊤, x.1 < ⊤ → y.1 < ⊤ → z.1 < ⊤ → w.1 < ⊤ →
        x.1 ≤ y.1 → z.1 ≤ w.1 → (T1 x z).1 ≤ (T1 y w).1) →
      (∀ x y z w : Seg L ⊥ a, x.1 < a → y.1 < a → z.1 < a → w.1 < a →
        x.1 ≤ y.1 → z.1 ≤ w.1 → (T2 x z).1 ≤ (T2 y w).1) →
      ((∀ z : L, ¬ Incomp a z) ∨
        (∀ z : L, Incomp a z →
          (T2 ⟨z ⊓ a, bot_le, inf_le_right⟩ ⟨a, bot_le, le_rfl⟩).1 = z ⊓ a)) →
      ∀ (T1' : Seg L a ⊤ → Seg L a ⊤ → Seg L a ⊤)
        (T2' : Seg L ⊥ a → Seg L ⊥ a → Seg L ⊥ a),
        (∀ x y : Seg L a ⊤, ¬ B1mem x.1 y.1 → T1' x y = T1 x y) →
        (∀ x y : Seg L ⊥ a, ¬ B2mem a x.1 y.1 → T2' x y = T2 x y) →
        TnL L (eyOp a T1' T2')

end Audit.A4150s18
