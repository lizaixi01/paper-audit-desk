import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4150s17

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

def IncOp (L : Type*) [Lattice L] (T : L → L → L) : Prop :=
  ∀ x y z w : L, x ≤ y → z ≤ w → T x z ≤ T y w

def IncHalf {L : Type*} [Lattice L] (a b : L)
    (T : Seg L a b → Seg L a b → Seg L a b) : Prop :=
  ∀ x y z w : Seg L a b, x.1 < b → y.1 < b → z.1 < b → w.1 < b →
    x.1 ≤ y.1 → z.1 ≤ w.1 → (T x z).1 ≤ (T y w).1

def claim_1 : Prop :=
  ∀ (L : Type*) [Lattice L] [BoundedOrder L] (a : L),
    a ≠ ⊥ → a ≠ ⊤ →
    ∀ (T1 : Seg L a ⊤ → Seg L a ⊤ → Seg L a ⊤)
      (T2 : Seg L ⊥ a → Seg L ⊥ a → Seg L ⊥ a),
      (∀ x y, T1 x y = T1 y x) → (∀ x y, T2 x y = T2 y x) →
      (∀ x y, (T1 x y).1 ≤ x.1 ⊓ y.1) → (∀ x y, (T2 x y).1 ≤ x.1 ⊓ y.1) →
      IncHalf a ⊤ T1 → IncHalf ⊥ a T2 →
      ((∀ z : L, ¬ (¬ z ≤ a ∧ ¬ a ≤ z)) ∨
        (∀ z : L, (¬ z ≤ a ∧ ¬ a ≤ z) →
          (T2 ⟨z ⊓ a, bot_le, inf_le_right⟩ ⟨a, bot_le, le_rfl⟩).1 = z ⊓ a)) →
      IncOp L (eyOp a T1 T2) ∧
        (∀ x y, eyOp a T1 T2 x y = eyOp a T1 T2 y x) ∧
        (∀ x, eyOp a T1 T2 ⊤ x = x)

end Audit.A4150s17
