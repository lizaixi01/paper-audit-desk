import Mathlib
import Audit.A5075
import Audit.A5075s32

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8112

open Audit.A5075
open Audit.A5075s32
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

theorem solution : Audit.A5075.claim_32 ↔ Audit.A5075s32.claim_1 := by
  constructor
  · rintro orig F U k e ⟨ik,ie,c,n,t,w,top,d⟩ y u v p q s r l h
    obtain ⟨a,b,side⟩ := orig F k U e (nullBoth.mpr n) c ik (unitBoth.mpr t) ie w top d
      y u v p q s r l h
    exact ⟨⟨a,b⟩,side⟩
  intro alt F k U e n c ik t ie w top d y u v p q s r l h
  obtain ⟨⟨a,b⟩,side⟩ := alt F U k e ⟨ik,ie,c,nullBoth.mp n,unitBoth.mp t,w,top,d⟩
    y u v p q s r l h
  exact ⟨a,b,side⟩

end Sub.S8112
