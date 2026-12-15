import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4150s14

-- L1 is the five-element lattice of Example 3: z=0 < b < a < o=1, z < b < c < o, a and c incomparable

abbrev Seg (L : Type*) [Lattice L] (a b : L) := {x : L // a ≤ x ∧ x ≤ b}

open Classical in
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

inductive L1 : Type
  | z : L1
  | b : L1
  | a : L1
  | c : L1
  | o : L1
deriving DecidableEq

instance : Fintype L1 where
  elems := {L1.z, L1.b, L1.a, L1.c, L1.o}
  complete := by intro x; cases x <;> simp

def L1.leB : L1 → L1 → Bool
  | .z, _ => true
  | _, .o => true
  | .b, .b => true
  | .b, .a => true
  | .b, .c => true
  | .a, .a => true
  | .c, .c => true
  | _, _ => false

def L1.le (x y : L1) : Prop := L1.leB x y = true

instance (x y : L1) : Decidable (L1.le x y) :=
  inferInstanceAs (Decidable (L1.leB x y = true))

instance : PartialOrder L1 where
  le := L1.le
  le_refl := by intro x; cases x <;> decide
  le_trans := by intro x y z h1 h2; cases x <;> cases y <;> cases z <;> simp_all [L1.le, L1.leB]
  le_antisymm := by intro x y h1 h2; cases x <;> cases y <;> simp_all [L1.le, L1.leB]

instance (x y : L1) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (L1.le x y))

def L1.infB : L1 → L1 → L1
  | .z, _ => .z
  | _, .z => .z
  | .o, x => x
  | x, .o => x
  | .a, .a => .a
  | .c, .c => .c
  | .b, _ => .b
  | _, .b => .b
  | _, _ => .b

def L1.supB : L1 → L1 → L1
  | .o, _ => .o
  | _, .o => .o
  | .z, x => x
  | x, .z => x
  | .a, .a => .a
  | .c, .c => .c
  | .a, .c => .o
  | .c, .a => .o
  | .b, .b => .b
  | .b, .a => .a
  | .b, .c => .c
  | .a, .b => .a
  | .c, .b => .c

instance : SemilatticeInf L1 where
  inf := L1.infB
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance : SemilatticeSup L1 where
  sup := L1.supB
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide

instance : Lattice L1 where
  __ := (inferInstance : SemilatticeInf L1)
  __ := (inferInstance : SemilatticeSup L1)

instance : BoundedOrder L1 where
  top := .o
  le_top := by decide
  bot := .z
  bot_le := by decide

def claim_1 : Prop :=
  let a : L1 := .a
  let T1 : Seg L1 a ⊤ → Seg L1 a ⊤ → Seg L1 a ⊤ := fun _ _ => ⟨a, le_rfl, le_top⟩
  let T2 : Seg L1 ⊥ a → Seg L1 ⊥ a → Seg L1 ⊥ a := fun _ _ => ⟨⊥, le_rfl, bot_le⟩
  ¬ TnL L1 (eyOp a T1 T2)

end Audit.A4150s14
