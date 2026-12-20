import Mathlib
import Audit.A5075
import Audit.A5075s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5075s6

-- Revalidation of the structural proof in Sub.S8183 originally submitted by ysuny1172.
open Audit.A5075
open Audit.A5075s6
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

theorem zBoth : Zed F k ↔ relaxedData F k := by
  constructor
  · intro z
    refine ⟨inclBoth.mp z.inc,z.atBot,z.atTop,fun t => ⟨z.absorb t,?_⟩⟩
    exact le_antisymm ((z.inc le_top le_rfl).trans (z.atTop _ le_rfl).le)
      ((z.atBot _ le_rfl).ge.trans (z.inc bot_le le_rfl))
  rintro ⟨inc,l,r,a⟩
  exact ⟨inclBoth.mpr inc,l,r,fun x => (a x).1⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5075.claim_6 ↔ Audit.A5075s6.claim_1 := by
  constructor
  · intro orig F U k z c t s d
    exact sameLaw.mp (orig F k U (zBoth.mpr z) c (unitBoth.mpr t) s d)
  intro alt F k U z c t s d
  exact sameLaw.mpr (alt F U k (zBoth.mp z) c (unitBoth.mp t) s d)

end Sub.S5075s6
