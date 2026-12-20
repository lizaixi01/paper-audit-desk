import Mathlib
import Audit.A5075
import Audit.A5075s30

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5075s30

-- Revalidation of the structural proof in Sub.S8108 originally submitted by ysuny1172.
open Audit.A5075
open Audit.A5075s30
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

-- Once the intermediate output is strictly below the top, the
-- conditional law supplies the rest of the printed inference.
theorem completeBelow (d : CDl F U) : belowInference F U ↔
    ∀ y u v, F y (U u v) < ⊤ →
      U u v < ⊤ ∧ F y (U u v) = U (F y u) (F y v) ∧ U (F y u) (F y v) < ⊤ := by
  constructor
  · intro h y u v lt
    have step := h y u v lt
    have eq := d y u v step
    exact ⟨step,eq,eq.symm.trans_lt lt⟩
  intro h y u v lt
  exact (h y u v lt).1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5075.claim_30 ↔ Audit.A5075s30.claim_1 := by
  constructor
  · rintro orig F U k e ⟨ik,ie,c,n,t,w,top,d⟩
    exact (completeBelow d).mp (orig F k U e (nullBoth.mpr n) c ik (unitBoth.mpr t) ie w top d)
  intro alt F k U e n c ik t ie w top d
  exact (completeBelow d).mpr (alt F U k e ⟨ik,ie,c,nullBoth.mp n,unitBoth.mp t,w,top,d⟩)

end Sub.S5075s30
