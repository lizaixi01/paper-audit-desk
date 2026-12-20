import Mathlib
import Audit.A5075
import Audit.A5075s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5075s31

-- Revalidation of the structural proof in Sub.S8110 originally submitted by ysuny1172.
open Audit.A5075
open Audit.A5075s31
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

theorem zBoth : Zed F k ↔ relaxedData F k := by
  constructor
  · intro z
    refine ⟨inclBoth.mp z.inc,z.atBot,z.atTop,fun t => ⟨z.absorb t,?_⟩⟩
    exact le_antisymm ((z.inc le_top le_rfl).trans (z.atTop _ le_rfl).le)
      ((z.atBot _ le_rfl).ge.trans (z.inc bot_le le_rfl))
  rintro ⟨inc,l,r,a⟩
  exact ⟨inclBoth.mpr inc,l,r,fun x => (a x).1⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5075.claim_31 ↔ Audit.A5075s31.claim_1 := by
  constructor
  · intro orig F U k z c t s d
    exact (completeBelow d).mp (orig F k U (zBoth.mpr z) c (unitBoth.mpr t) s d)
  intro alt F k U z c t s d
  exact (completeBelow d).mpr (alt F U k (zBoth.mp z) c (unitBoth.mp t) s d)

end Sub.S5075s31
