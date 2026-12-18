import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s26

private inductive BG
  | b | d | h | c | g
  deriving DecidableEq

private def leBoolBG : BG → BG → Bool
  | .b, _ => true
  | _, .g => true
  | .d, .d | .d, .h => true
  | .d, _ => false
  | .h, .h => true
  | .h, _ => false
  | .c, .c => true
  | .c, _ => false
  | .g, _ => false

private def leBG (x y : BG) : Prop :=
  leBoolBG x y = true

private def isLUBBG (P : BG → Prop) (s : BG) : Prop :=
  (∀ y, P y → leBG y s) ∧ (∀ u, (∀ y, P y → leBG y u) → leBG s u)

private def t1 (_ _ : BG) : BG :=
  .b

private inductive ZB
  | z | a | b
  deriving DecidableEq

private def leBoolZB : ZB → ZB → Bool
  | .z, _ => true
  | .a, .a | .a, .b => true
  | .a, .z => false
  | .b, .b => true
  | .b, _ => false

private def leZB (x y : ZB) : Prop :=
  leBoolZB x y = true

private def isLUBZB (P : ZB → Prop) (s : ZB) : Prop :=
  (∀ y, P y → leZB y s) ∧ (∀ u, (∀ y, P y → leZB y u) → leZB s u)

private def f0 : ZB → ZB
  | .z => .z
  | .a => .z
  | .b => .a

private def inIm (y : ZB) : Prop :=
  ∃ x : ZB, f0 x = y

private def isLUBInIm (P : ZB → Prop) (s : ZB) : Prop :=
  inIm s ∧ (∀ y, P y → leZB y s) ∧ (∀ u, inIm u → (∀ y, P y → leZB y u) → leZB s u)

private def isGLBInIm (x y m : ZB) : Prop :=
  inIm m ∧ leZB m x ∧ leZB m y ∧ (∀ u, inIm u → leZB u x → leZB u y → leZB u m)

def claim_1 : Prop :=
  ((∀ x y z : BG, leBG y z → leBG (t1 x y) (t1 x z)) ∧
   (∀ x y : BG, t1 x y = t1 y x) ∧
   (∀ x y z : BG, t1 (t1 x y) z = t1 x (t1 y z)) ∧
   (∀ x y : BG, leBG (t1 x y) x ∧ leBG (t1 x y) y) ∧
   (∀ (x : BG) (S : Set BG), S.Nonempty →
     ∀ s : BG, isLUBBG (fun y => y ∈ S) s →
       isLUBBG (fun z => ∃ y ∈ S, t1 x y = z) (t1 x s))) ∧
  ((∀ x : ZB, leZB (f0 x) x) ∧
   (∀ x : ZB, f0 (f0 x) = f0 x) ∧
   (∀ (S : Set ZB), S.Nonempty →
     ∀ s : ZB, isLUBZB (fun y => y ∈ S) s →
       isLUBZB (fun z => ∃ y ∈ S, f0 y = z) (f0 s)) ∧
   (∀ (p : ZB), inIm p →
     ∀ (S : Set ZB), S.Nonempty → (∀ y ∈ S, inIm y) →
       (∃ s, isLUBInIm (fun y => y ∈ S) s) ∧
       (∀ s m, isLUBInIm (fun y => y ∈ S) s → isGLBInIm p s m →
         isLUBInIm (fun q => ∃ y ∈ S, isGLBInIm p y q) m)))

end Audit.A4765s26
