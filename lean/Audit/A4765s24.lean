import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s24

private inductive L24
  | z | a | b | c | d | h | g | e | f | top
  deriving DecidableEq

private def leBool24 : L24 → L24 → Bool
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

private def le24 (x y : L24) : Prop :=
  leBool24 x y = true

private def isLUB24 (P : L24 → Prop) (s : L24) : Prop :=
  (∀ y, P y → le24 y s) ∧ (∀ u, (∀ y, P y → le24 y u) → le24 s u)

private def t9 : L24 → L24 → L24
  | .z, _ => .z
  | _, .z => .z
  | .a, _ => .a
  | _, .a => .a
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
  (∀ x : L24, t9 L24.top x = x) ∧
  (∀ x y z : L24, le24 y z → le24 (t9 x y) (t9 x z)) ∧
  (∀ x y : L24, t9 x y = t9 y x) ∧
  (∀ x y z : L24, t9 (t9 x y) z = t9 x (t9 y z)) ∧
  (∀ (x : L24) (S : Set L24), S.Nonempty →
    ∀ s : L24, isLUB24 (fun y => y ∈ S) s →
      isLUB24 (fun z => ∃ y ∈ S, t9 x y = z) (t9 x s))

end Audit.A4765s24
