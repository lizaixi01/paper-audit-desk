import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5039s16

structure IntervalI where
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  hab : a ≤ b
  hb : b ≤ 1

def iMeet (x y : IntervalI) : IntervalI where
  a := min x.a y.a
  b := min x.b y.b
  ha := le_min x.ha y.ha
  hab := min_le_min x.hab y.hab
  hb := le_trans (min_le_left _ _) x.hb

def iJoin (x y : IntervalI) : IntervalI where
  a := max x.a y.a
  b := max x.b y.b
  ha := le_trans x.ha (le_max_left _ _)
  hab := max_le_max x.hab y.hab
  hb := max_le x.hb y.hb

def iSub (x y : IntervalI) : Prop :=
  y.a ≤ x.a ∧ x.b ≤ y.b

noncomputable def iOstarVal (x y : IntervalI) : ℝ :=
  sSup {r : ℝ | ∃ u v : ℝ, x.a ≤ u ∧ u ≤ x.b ∧ y.a ≤ v ∧ v ≤ y.b ∧ r = u * v}

lemma iOstarVal_mem (x y : IntervalI) : 0 ≤ iOstarVal x y ∧ iOstarVal x y ≤ 1 := by
  have hne : {r : ℝ | ∃ u v : ℝ, x.a ≤ u ∧ u ≤ x.b ∧ y.a ≤ v ∧ v ≤ y.b ∧ r = u * v}.Nonempty :=
    ⟨x.a * y.a, x.a, y.a, le_rfl, x.hab, le_rfl, y.hab, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ u v : ℝ, x.a ≤ u ∧ u ≤ x.b ∧ y.a ≤ v ∧ v ≤ y.b ∧ r = u * v} := by
    refine ⟨1, ?_⟩
    rintro r ⟨u, v, hua, hub, hva, hvb, rfl⟩
    have hu0 : 0 ≤ u := le_trans x.ha hua
    have hv0 : 0 ≤ v := le_trans y.ha hva
    have hu1 : u ≤ 1 := le_trans hub x.hb
    have hv1 : v ≤ 1 := le_trans hvb y.hb
    nlinarith
  refine ⟨?_, csSup_le hne ?_⟩
  · exact le_trans (mul_nonneg x.ha y.ha) (le_csSup hbdd ⟨x.a, y.a, le_rfl, x.hab, le_rfl, y.hab, rfl⟩)
  · rintro r ⟨u, v, hua, hub, hva, hvb, rfl⟩
    have hu0 : 0 ≤ u := le_trans x.ha hua
    have hv0 : 0 ≤ v := le_trans y.ha hva
    have hu1 : u ≤ 1 := le_trans hub x.hb
    have hv1 : v ≤ 1 := le_trans hvb y.hb
    nlinarith

noncomputable def iOstar (x y : IntervalI) : IntervalI where
  a := iOstarVal x y
  b := iOstarVal x y
  ha := (iOstarVal_mem x y).1
  hab := le_rfl
  hb := (iOstarVal_mem x y).2

/-- Proposition 10 of 2004.03593v1: ostar satisfies condition (5). -/
def claim_1 : Prop :=
  ∀ x y z : IntervalI, iOstar x (iMeet y z) = iMeet (iOstar x y) (iOstar x z)

end Audit.A5039s16
