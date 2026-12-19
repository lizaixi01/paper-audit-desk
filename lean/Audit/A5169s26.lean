import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s26

/-!
Blind formalization of Example 3.3 (ii) conditions from arXiv:2211.17105v1:
on the 16-element bounded lattice L1 (Fig. 1) with f2 from Table 6, f2 satisfies
conditions (i), (iii), (iv), (v) of Theorem 3.1 and fails condition (ii).
-/

inductive L1 : Type
  | bot | x1 | x2 | e1 | x3 | x4 | x5 | x6 | a | x7 | x8 | x9 | e2 | x10 | x11 | top
  deriving DecidableEq

def L1.cov : L1 → L1 → Bool
  | .bot, .x1 => true
  | .x1, .x2 => true
  | .x2, .e1 => true
  | .x2, .x3 => true
  | .e1, .x4 => true
  | .e1, .x5 => true
  | .x3, .x4 => true
  | .x3, .x8 => true
  | .x4, .x7 => true
  | .x4, .a => true
  | .x5, .x6 => true
  | .x5, .a => true
  | .x6, .x9 => true
  | .x7, .e2 => true
  | .x8, .x11 => true
  | .a, .x9 => true
  | .x9, .e2 => true
  | .e2, .x10 => true
  | .x10, .x11 => true
  | .x11, .top => true
  | _, _ => false

def L1.all : List L1 :=
  [.bot, .x1, .x2, .e1, .x3, .x4, .x5, .x6, .a, .x7, .x8, .x9, .e2, .x10, .x11, .top]

def L1.step (r : L1 → L1 → Bool) (u v : L1) : Bool :=
  r u v || L1.all.any (fun w => r u w && L1.cov w v)

def L1.leBool (u v : L1) : Bool :=
  Nat.iterate L1.step 15 (fun x y => decide (x = y)) u v

def L1.le (u v : L1) : Prop := L1.leBool u v = true

def L1.comp (u v : L1) : Prop := L1.le u v ∨ L1.le v u

noncomputable def f2 : L1 → EReal
  | .bot => (-11 : EReal)
  | .x1  => (-8 : EReal)
  | .x2  => (-4 : EReal)
  | .x3  => (6 : EReal)
  | .x4  => (9 : EReal)
  | .e1  => (0 : EReal)
  | .x5  => (12 : EReal)
  | .x6  => (14 : EReal)
  | .a   => (15 : EReal)
  | .x7  => (13 : EReal)
  | .x8  => (11 : EReal)
  | .x9  => (17 : EReal)
  | .e2  => (18 : EReal)
  | .x10 => (20 : EReal)
  | .x11 => (22 : EReal)
  | .top => (24 : EReal)

def isSummand (A : Set EReal) (x s : EReal) : Prop :=
  x ≠ 0 ∧ s ≠ 0 ∧ x ∈ A ∧ s ∈ A ∧ ∃ b ∈ A, x = s + b ∧ 0 < s * b

def cond1 : Prop :=
  ∀ x y : L1,
    ((0 ≤ f2 x ∧ f2 x ≤ f2 .a ∧ 0 ≤ f2 y ∧ f2 y ≤ f2 .a) ∨ (f2 x ≤ 0 ∧ f2 y ≤ 0)) →
    min (f2 x + f2 y) (f2 .a) ∈ Set.range f2 ∨ min (f2 x + f2 y) (f2 .a) < f2 .bot

def cond2 : Prop :=
  ∀ x y : L1,
    ((0 ≤ f2 x ∧ f2 x ≤ f2 .a ∧ 0 ≤ f2 y ∧ f2 y ≤ f2 .a) ∨ (f2 x ≤ 0 ∧ f2 y ≤ 0)) →
    (∃ z : L1, isSummand (Set.range f2) (f2 x) (f2 z) ∧ isSummand (Set.range f2) (f2 y) (f2 z)) →
    L1.comp x y

def cond3 : Prop :=
  ∀ x y : L1,
    f2 x < 0 → 0 < f2 y → f2 y ≤ f2 .a → (L1.le x .e1 ∧ x ≠ .e1) → L1.comp x y

def cond4 : Prop :=
  ∀ x y : L1,
    ((f2 .a ≤ f2 x ∧ f2 x < f2 y) ∨ (f2 x < 0 ∧ 0 < f2 .a ∧ f2 .a ≤ f2 y)) →
    L1.comp x y

def cond5 : Prop :=
  ∀ x y : L1,
    0 < f2 x → f2 x < f2 .a → 0 < f2 y → f2 y < f2 .a →
    ∀ w : L1, f2 w = f2 x + f2 y → 0 < f2 x + f2 y → f2 x + f2 y ≤ f2 .a →
    L1.comp w .a

def claim_1 : Prop :=
  cond1 ∧ ¬ cond2 ∧ cond3 ∧ cond4 ∧ cond5

end Audit.A5169s26
