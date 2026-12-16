import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3254s19

def AplusBC (F : Type) [Field F] [DecidableEq F] (A B C : Finset F) : Finset F :=
  (A ×ˢ (B ×ˢ C)).image (fun p => p.1 + p.2.1 * p.2.2)

def point_set (F : Type) [Field F] [DecidableEq F] (A B C : Finset F) : Finset (F × F) :=
  C ×ˢ AplusBC F A B C

def line_set (F : Type) [Field F] [DecidableEq F] (A B : Finset F) : Finset (F × F) :=
  A ×ˢ B

def points_on_line (F : Type) [Field F] [DecidableEq F] (ab : F × F) (P : Finset (F × F)) : ℕ :=
  (P.filter (fun (p : F × F) => p.2 = ab.1 + ab.2 * p.1)).card

def incidence_count (F : Type) [Field F] [DecidableEq F] (P L : Finset (F × F)) : ℕ :=
  ((P ×ˢ L).filter (fun (p : (F × F) × (F × F)) => p.1.2 = p.2.1 + p.2.2 * p.1.1)).card

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (A B C : Finset F),
    (∀ ab ∈ line_set F A B, points_on_line F ab (point_set F A B C) = C.card) ∧
    incidence_count F (point_set F A B C) (line_set F A B) = A.card * B.card * C.card

end Audit.A3254s19
