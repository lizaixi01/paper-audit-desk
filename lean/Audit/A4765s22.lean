import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s22

private inductive L22
  | z | a | b | c | d | h | g | e | f | top
  deriving DecidableEq

private def leBool22 : L22 → L22 → Bool
  | .z, _ => true
  | _, .top => true
  | .a, .z => false
  | .a, _ => true
  | .b, .z | .b, .a => false
  | .b, _ => true
  | .c, .c | .c, .g | .c, .e | .c, .f => true
  | .c, _ => false
  | .d, .d | .d, .h | .d, .g | .d, .e | .d, .f => true
  | .d, _ => false
  | .h, .h | .h, .g | .h, .e | .h, .f => true
  | .h, _ => false
  | .g, .g | .g, .e | .g, .f => true
  | .g, _ => false
  | .e, .e => true
  | .e, _ => false
  | .f, .f => true
  | .f, _ => false
  | .top, _ => false

private def le22 (x y : L22) : Prop :=
  leBool22 x y = true

private def isLUB22 (P : L22 → Prop) (s : L22) : Prop :=
  (∀ y, P y → le22 y s) ∧ (∀ u, (∀ y, P y → le22 y u) → le22 s u)

private def t7 : L22 → L22 → L22
  | .z, _ => .z
  | _, .z => .z
  | .a, .a => .z
  | .a, _ => .a
  | _, .a => .a
  | .b, .b => .a
  | .b, _ => .b
  | _, .b => .b
  | .c, .c | .c, .d | .c, .h | .c, .g => .b
  | .c, _ => .c
  | .d, .c | .d, .d | .d, .h | .d, .g => .b
  | .d, _ => .d
  | .h, .c | .h, .d | .h, .h | .h, .g => .b
  | .h, _ => .h
  | .g, .c | .g, .d | .g, .h | .g, .g => .b
  | .g, _ => .g
  | .e, .c => .c
  | .e, .d => .d
  | .e, .h => .h
  | .e, .g => .g
  | .e, .e => .e
  | .e, .f => .g
  | .e, .top => .e
  | .f, .c => .c
  | .f, .d => .d
  | .f, .h => .h
  | .f, .g => .g
  | .f, .e => .g
  | .f, .f => .f
  | .f, .top => .f
  | .top, .c => .c
  | .top, .d => .d
  | .top, .h => .h
  | .top, .g => .g
  | .top, .e => .e
  | .top, .f => .f
  | .top, .top => .top

def claim_1 : Prop :=
  (∀ x : L22, t7 L22.top x = x) ∧
  (∀ x y z : L22, le22 y z → le22 (t7 x y) (t7 x z)) ∧
  (∀ x y : L22, t7 x y = t7 y x) ∧
  (∀ x y z : L22, t7 (t7 x y) z = t7 x (t7 y z)) ∧
  (∀ (x : L22) (S : Set L22), S.Nonempty →
    ∀ s : L22, isLUB22 (fun y => y ∈ S) s →
      isLUB22 (fun z => ∃ y ∈ S, t7 x y = z) (t7 x s))

end Audit.A4765s22
