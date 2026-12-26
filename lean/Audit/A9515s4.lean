import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9515s4

def bitXor (a b : Bool) : Bool :=
  if a then Bool.not b else b

def bitAnd (a b : Bool) : Bool :=
  a && b

def nonlocalEqualityValue
    (x1 x2 x3 y1 y2 y3 : Bool) : Bool :=
  (bitXor x1 y1 == bitXor x2 y2) &&
    (bitXor x2 y2 == bitXor x3 y3)

def perfectNLB (u v a b : Bool) : Prop :=
  bitXor a b = bitAnd u v

def computableWithTwoPerfectNLBs
    (target : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Prop :=
  ∃ (firstA : Bool → Bool → Bool → Bool)
    (firstB : Bool → Bool → Bool → Bool)
    (secondA : Bool → Bool → Bool → Bool → Bool)
    (secondB : Bool → Bool → Bool → Bool → Bool)
    (finalA : Bool → Bool → Bool → Bool → Bool → Bool)
    (finalB : Bool → Bool → Bool → Bool → Bool → Bool),
    ∀ (x1 x2 x3 y1 y2 y3 a1 a2 b1 b2 : Bool),
      perfectNLB (firstA x1 x2 x3) (firstB y1 y2 y3) a1 b1 →
      perfectNLB (secondA x1 x2 x3 a1) (secondB y1 y2 y3 b1) a2 b2 →
      bitXor (finalA x1 x2 x3 a1 a2) (finalB y1 y2 y3 b1 b2) =
        target x1 x2 x3 y1 y2 y3

def claim_1 : Prop :=
  computableWithTwoPerfectNLBs nonlocalEqualityValue

end Audit.A9515s4
