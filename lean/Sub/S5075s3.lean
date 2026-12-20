import Mathlib
import Audit.A5075
import Audit.A5075s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5075s3

-- Revalidation of the structural proof in Sub.S8102 originally submitted by ysuny1172.
open Audit.A5075
open Audit.A5075s3 hiding Op

variable {F U D : Audit.A5075.Op} {a b k e x y : Pt}

theorem orderBoth : inc2 F ↔ orderPreserving F := by
  constructor
  · intro p
    exact ⟨fun _ _ _ h => p le_rfl h, fun _ _ _ h => p h le_rfl⟩
  rintro ⟨p,q⟩ x y z w i j
  exact (q z i).trans (p y j)

theorem sameUnit : Uni U e ↔ unitOp U e := by
  constructor
  · intro p
    exact ⟨orderBoth.mp p.inc,p.comm,p.assoc,p.unit⟩
  rintro ⟨inc,c,d,u⟩
  exact ⟨⟨c,d,orderBoth.mpr inc⟩,u⟩

theorem sameNull : Null F k ↔ relaxed F k ∧ (∀ x y, F x y = F y x) ∧
    (∀ x y z, F (F x y) z = F x (F y z)) := by
  constructor
  · intro p
    exact ⟨⟨orderBoth.mp p.inc,p.atBot,p.atTop,fun x => ⟨p.absorb x,p.rightAbsorb x⟩⟩,
      p.comm,p.assoc⟩
  rintro ⟨⟨inc,lo,hi,_⟩,c,d⟩
  exact ⟨⟨c,d,orderBoth.mpr inc⟩,lo,hi⟩

theorem sameExt (D : Audit.A5075.Op) : extOp D = extension D := by
  funext f g x
  apply le_antisymm
  · apply conv_le
    intro y z h
    exact le_sSup (s := {u | ∃ y z, D y z = x ∧ u = min (f y) (g z)}) ⟨y,z,h,rfl⟩
  apply sSup_le
  rintro _ ⟨y,z,h,rfl⟩
  exact le_conv (S := (· ⊓ ·)) (f := f) (g := g) h

theorem sameLaw : extLeft F U ↔ (∀ f, convexTruth f → ∀ g h,
    extension F f (extension U g h) = extension U (extension F f g) (extension F f h)) := by
  simp only [extLeft,sameExt]
  rfl

-- Transport any pair of extension laws at fixed operations. Separating
-- the premise from the convolution identity makes the dependency explicit.
theorem laws (F U : Audit.A5075.Op) (k e : Pt) (P Q : Prop) (pq : P ↔ Q) :
    (Null F k → cOp F → Uni U e → idemp U → P) ↔
    (relaxed F k → (∀ x y, F x y = F y x) → (∀ x y z, F (F x y) z = F x (F y z)) →
      Continuous (Function.uncurry F) → unitOp U e → (∀ x, U x x = x) → Q) := by
  rw [sameNull,and_imp,and_imp]
  exact imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr Iff.rfl
    (imp_congr Iff.rfl (imp_congr sameUnit (imp_congr Iff.rfl pq)))))

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5075.claim_3 ↔ Audit.A5075s3.claim_1 := by
  unfold Audit.A5075.claim_3 Audit.A5075s3.claim_1
  apply forall_congr'
  intro F
  conv_rhs => rw [forall_comm]
  exact forall_congr' fun k => forall_congr' fun U => forall_congr' fun e =>
    laws F U k e _ _ sameLaw

end Sub.S5075s3
