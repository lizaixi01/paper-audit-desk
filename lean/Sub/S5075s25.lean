import Mathlib
import Audit.A5075
import Audit.A5075s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5075s25

-- Revalidation of the structural proof in Sub.S8075 originally submitted by ysuny1172.
open Audit.A5075
open Audit.A5075s25 hiding Op
open Set
variable {F U : Audit.A5075.Op} {a b k e : Pt}

theorem bothInc : inc2 F ↔ orderPreserving F := by
  constructor
  · intro p
    exact ⟨fun _ _ _ h => p le_rfl h, fun _ _ _ h => p h le_rfl⟩
  rintro ⟨p,q⟩ x y z w i j
  exact (q z i).trans (p y j)

theorem bothUnit : Uni U e ↔ unitOp U e := by
  constructor
  · intro p
    exact ⟨bothInc.mp p.inc,p.comm,p.assoc,p.unit⟩
  rintro ⟨inc,c,d,u⟩
  exact ⟨⟨c,d,bothInc.mpr inc⟩,u⟩

-- Equivalence of classifications is uniform in the two operation tables.
theorem pairCriterion (e : Pt) (U L H : Audit.A5075.Op) (P : Prop) :
    (inner e → Uni U e → P → U = L ∨ U = H) ↔
    (⊥ < e → e < ⊤ → unitOp U e → P →
      (∀ x y, U x y = L x y) ∨ (∀ x y, U x y = H x y)) := by
  rw [Audit.A5075.inner,and_imp]
  apply imp_congr Iff.rfl
  apply imp_congr Iff.rfl
  apply imp_congr bothUnit
  apply imp_congr Iff.rfl
  simp only [funext_iff]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5075.claim_25 ↔ Audit.A5075s25.claim_1 := by
  unfold Audit.A5075.claim_25 Audit.A5075s25.claim_1
  exact forall_congr' fun e => forall_congr' fun U =>
    pairCriterion e U (lower e) (upper e) (idemp U)

end Sub.S5075s25
