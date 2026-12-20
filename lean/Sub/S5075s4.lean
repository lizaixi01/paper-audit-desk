import Mathlib
import Audit.A5075
import Audit.A5075s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5075s4

-- Revalidation of the structural proof in Sub.S8179 originally submitted by ysuny1172.
open Audit.A5075
open Audit.A5075s4
variable {F U : Op} {k e : Pt}

theorem inclBoth : inc2 F ↔ risingOp F := by
  constructor
  · intro m; exact ⟨fun _ _ _ r => m le_rfl r,fun _ _ _ r => m r le_rfl⟩
  rintro ⟨right,left⟩ x y z w a b
  exact (left z a).trans (right y b)

theorem unitBoth : Uni U e ↔ unitary U e := by
  constructor
  · intro t;exact ⟨inclBoth.mp t.inc,t.unit,t.comm,t.assoc⟩
  rintro ⟨i,u,c,a⟩
  exact ⟨⟨c,a,inclBoth.mpr i⟩,u⟩

theorem nullBoth : Null F k ↔ nullData F k := by
  constructor
  · intro z
    exact ⟨inclBoth.mp z.inc,z.comm,z.assoc,z.atBot,z.atTop,z.absorb⟩
  rintro ⟨i,c,a,b,t,_⟩
  exact ⟨⟨c,a,inclBoth.mpr i⟩,b,t⟩

theorem sameExt (D : Audit.A5075.Op) : extOp D = extend D := by
  funext f g x
  apply le_antisymm
  · apply conv_le
    intro y z h
    exact le_sSup (s := {u | ∃ y z, D y z = x ∧ u = min (f y) (g z)}) ⟨y,z,h,rfl⟩
  apply sSup_le
  rintro _ ⟨y,z,h,rfl⟩
  exact le_conv (S := (· ⊓ ·)) (f := f) (g := g) h


theorem sameLaw : extLeft F U ↔ distribution F U := by
  simp only [extLeft,sameExt]
  constructor
  · intro old f c g h z
    exact congrFun (old f c g h) z
  intro alt f c g h
  exact funext (alt f c g h)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5075.claim_4 ↔ Audit.A5075s4.claim_1 := by
  constructor
  · rintro orig F U k e ⟨ik,ie,c,n,t,w,top,d⟩
    exact sameLaw.mp (orig F k U e (nullBoth.mpr n) c ik (unitBoth.mpr t) ie w top d)
  intro alt F k U e n c ik t ie w top d
  exact sameLaw.mpr (alt F U k e ⟨ik,ie,c,nullBoth.mp n,unitBoth.mp t,w,top,d⟩)

end Sub.S5075s4
