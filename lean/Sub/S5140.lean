import Mathlib
import Audit.A5039
import Audit.A5039s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5140

def segToI (u : Audit.A5039.Segment) : Audit.A5039s14.IntervalI where
  a := u.lo.1
  b := u.hi.1
  ha := u.lo.2.1
  hab := u.ordered
  hb := u.hi.2.2

def iToSeg (x : Audit.A5039s14.IntervalI) : Audit.A5039.Segment where
  lo := ⟨x.a, x.ha, le_trans x.hab x.hb⟩
  hi := ⟨x.b, le_trans x.ha x.hab, x.hb⟩
  ordered := x.hab

lemma iToSeg_segToI (u : Audit.A5039.Segment) : iToSeg (segToI u) = u := by
  cases u; rfl

lemma segToI_iToSeg (x : Audit.A5039s14.IntervalI) : segToI (iToSeg x) = x := by
  cases x; rfl

lemma segToI_inj : Function.Injective segToI :=
  Function.LeftInverse.injective iToSeg_segToI

lemma iSub_iff (u v : Audit.A5039.Segment) :
    Audit.A5039.included u v ↔ Audit.A5039s14.iSub (segToI u) (segToI v) := Iff.rfl

lemma segToI_meet (u v : Audit.A5039.Segment) :
    segToI (Audit.A5039.segMeet u v) = Audit.A5039s14.iMeet (segToI u) (segToI v) := rfl

lemma segToI_join (u v : Audit.A5039.Segment) :
    segToI (Audit.A5039.segJoin u v) = Audit.A5039s14.iJoin (segToI u) (segToI v) := rfl

lemma IntervalI_ext {x y : Audit.A5039s14.IntervalI} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases ha; cases hb; rfl

lemma segToI_circleOp (u v : Audit.A5039.Segment) :
    segToI (Audit.A5039.circleOp u v) = Audit.A5039s14.iOstar (segToI u) (segToI v) := by
  have hval : ((sSup (Audit.A5039.products u v) : Audit.A5039.Pt) : ℝ) = Audit.A5039s14.iOstarVal (segToI u) (segToI v) := by
    unfold Audit.A5039s14.iOstarVal
    have hne : {r : ℝ | ∃ a b : ℝ, (segToI u).a ≤ a ∧ a ≤ (segToI u).b ∧
        (segToI v).a ≤ b ∧ b ≤ (segToI v).b ∧ r = a * b}.Nonempty :=
      ⟨u.lo.1 * v.lo.1, u.lo.1, v.lo.1, le_rfl, u.ordered, le_rfl, v.ordered, rfl⟩
    have hbdd : BddAbove {r : ℝ | ∃ a b : ℝ, (segToI u).a ≤ a ∧ a ≤ (segToI u).b ∧
        (segToI v).a ≤ b ∧ b ≤ (segToI v).b ∧ r = a * b} := by
      refine ⟨1, ?_⟩
      rintro r ⟨a, b, ha1, ha2, hb1, hb2, rfl⟩
      have ha0 : 0 ≤ a := le_trans u.lo.2.1 ha1
      have hb0 : 0 ≤ b := le_trans v.lo.2.1 hb1
      have ha' : a ≤ 1 := le_trans ha2 u.hi.2.2
      have hb' : b ≤ 1 := le_trans hb2 v.hi.2.2
      nlinarith
    apply le_antisymm
    · change sSup (Audit.A5039.products u v) ≤
        ⟨Audit.A5039s14.iOstarVal (segToI u) (segToI v), Audit.A5039s14.iOstarVal_mem (segToI u) (segToI v)⟩
      refine sSup_le ?_
      rintro p ⟨x, hx, y, hy, rfl⟩
      exact le_csSup hbdd ⟨x.1, y.1, hx.1, hx.2, hy.1, hy.2, rfl⟩
    · refine csSup_le hne ?_
      rintro r ⟨a, b, ha1, ha2, hb1, hb2, rfl⟩
      let xa : Audit.A5039.Pt := ⟨a, le_trans u.lo.2.1 ha1, le_trans ha2 u.hi.2.2⟩
      let yb : Audit.A5039.Pt := ⟨b, le_trans v.lo.2.1 hb1, le_trans hb2 v.hi.2.2⟩
      exact (le_sSup (show xa * yb ∈ Audit.A5039.products u v from
        ⟨xa, ⟨ha1, ha2⟩, yb, ⟨hb1, hb2⟩, rfl⟩) : xa * yb ≤ sSup (Audit.A5039.products u v))
  apply IntervalI_ext <;> exact hval

theorem solution : Audit.A5039.claim_14 ↔ Audit.A5039s14.claim_1 := by
  unfold Audit.A5039.claim_14 Audit.A5039.inclusionLaw Audit.A5039s14.claim_1
  apply not_congr
  constructor
  · intro h x y z hxy
    have hxy' : Audit.A5039.included (iToSeg x) (iToSeg y) := by
      rw [iSub_iff, segToI_iToSeg, segToI_iToSeg]; exact hxy
    have res := h (iToSeg x) (iToSeg y) (iToSeg z) hxy'
    rw [iSub_iff, segToI_circleOp, segToI_circleOp, segToI_iToSeg, segToI_iToSeg, segToI_iToSeg] at res
    exact res
  · intro h u v w huv
    have res := h (segToI u) (segToI v) (segToI w) ((iSub_iff u v).mp huv)
    rw [iSub_iff, segToI_circleOp, segToI_circleOp]
    exact res

end Sub.S5140
