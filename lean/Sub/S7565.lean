import Mathlib
import Audit.A4800
import Audit.A4800s48

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7565

open Audit.A4800 Audit.A4800s48
open scoped Classical

theorem as_regular {L : Type} [Lattice L] {T : Bin L} :
    Regular Set.univ T ↔ orderedSemigroup T := by
  constructor
  · intro h
    exact ⟨fun x y => h.comm x trivial y trivial,
      fun x y z => h.assoc x trivial y trivial z trivial,
      fun x y z => h.inc x trivial y trivial z trivial⟩
  · rintro ⟨a,b,c⟩
    exact ⟨⟨fun _ _ _ _ => trivial, fun x _ y _ => a x y, fun x _ y _ z _ => b x y z⟩,
      fun x _ y _ z _ => c x y z⟩

theorem as_uni {L : Type} [Lattice L] {T : Bin L} {e : L} :
    Uni e T ↔ isUni e T := by
  constructor
  · intro h
    exact ⟨as_regular.mp h.toRegular,fun x => h.unit x trivial⟩
  · rintro ⟨h,unit⟩
    exact ⟨as_regular.mpr h,trivial,fun x _ => unit x⟩

theorem interior {L : Type} [Lattice L] [BoundedOrder L] {e : L} :
    middle e ↔ e ≠ ⊥ ∧ e ≠ ⊤ := by
  simp [middle,bot_lt_iff_ne_bot,lt_top_iff_ne_top]

theorem as_interval {L : Type} [Lattice L] {a b e : L} {T : Bin L}
    (ab : a ≤ b) (S : Set L) (he : S = Set.Icc a b) (h : e = b) :
    Neutral S e T ↔ intervalNorm a b T := by
  subst S
  subst e
  constructor
  · intro t
    exact ⟨t.unit,fun x hx y hy => ⟨t.mul x hx y hy,t.comm x hx y hy,
      fun z hz => ⟨t.inc x hx y hy z hz,t.assoc x hx y hy z hz⟩⟩⟩
  · rintro ⟨unit,p⟩
    exact ⟨⟨⟨fun x hx y hy => (p x hx y hy).1,
      fun x hx y hy => (p x hx y hy).2.1,
      fun x hx y hy z hz => ((p x hx y hy).2.2 z hz).2⟩,
      fun x hx y hy z hz => ((p x hx y hy).2.2 z hz).1⟩,
      ⟨ab,le_rfl⟩,unit⟩

theorem as_rising {L : Type} [Lattice L] {R : Bin L} :
    Rising Set.univ R ↔ orderedSemigroup R ∧ ∀ x y, x ⊔ y ≤ R x y := by
  constructor
  · intro r
    exact ⟨as_regular.mp r.toRegular,fun x y =>
      sup_le (r.above _ trivial _ trivial) (r.aboveR trivial trivial)⟩
  · rintro ⟨reg,up⟩
    exact ⟨as_regular.mpr reg,fun x _ y _ => le_sup_left.trans (up x y)⟩

theorem forms_agree {L : Type} [Lattice L] [BoundedOrder L]
    {e : L} {T R : Bin L} (he : middle e)
    (ht : Neutral (Low e) e T) (hr : Rising Set.univ R) :
    uR e T R = extendR e T R := by
  funext x y
  have parts (z : L) : z = ⊤ ∨ z = e ∨
      (z < e ∧ z ≤ e ∧ ¬ e ≤ z ∧ ¬ e < z ∧ z ≠ e ∧ z < ⊤ ∧ z ≠ ⊤) ∨
      (e < z ∧ e ≤ z ∧ ¬ z ≤ e ∧ ¬ z < e ∧ z ≠ e ∧ z < ⊤ ∧ z ≠ ⊤) ∨
      (sideways e z ∧ ¬z ≤ e ∧ ¬e ≤ z ∧ ¬z < e ∧ ¬e < z ∧ z ≠ e ∧ z < ⊤ ∧ z ≠ ⊤) := by
    by_cases a : z = ⊤
    · exact Or.inl a
    by_cases b : z = e
    · exact Or.inr (Or.inl b)
    have v := lt_top_iff_ne_top.mpr a
    refine Or.inr (Or.inr ?_)
    by_cases h : z ≤ e
    · have l := h.lt_of_ne b
      exact Or.inl ⟨l,h,l.not_ge,h.not_gt,b,v,a⟩
    by_cases g : e ≤ z
    · exact Or.inr (Or.inl ⟨g.lt_of_ne (Ne.symm b),g,h,g.not_gt,b,v,a⟩)
    exact Or.inr (Or.inr ⟨⟨h,g⟩,h,g,fun l => h l.le,fun l => g l.le,b,v,a⟩)
  have rt (z : L) : R ⊤ z = ⊤ := top_unique (hr.above _ trivial _ trivial)
  have tr (z : L) : R z ⊤ = ⊤ := top_unique (hr.aboveR trivial trivial)
  have tt : T e e = e := ht.unit e (Set.mem_Iic.mpr le_rfl)
  have htop := he.2
  have hne := htop.ne
  rcases parts x with rfl | rfl | ⟨x1,x2,x3,x4,x5,x6,x7⟩ |
      ⟨x1,x2,x3,x4,x5,x6,x7⟩ | ⟨x0,x1,x2,x3,x4,x5,x6,x7⟩ <;>
    rcases parts y with rfl | rfl | ⟨y1,y2,y3,y4,y5,y6,y7⟩ |
      ⟨y1,y2,y3,y4,y5,y6,y7⟩ | ⟨y0,y1,y2,y3,y4,y5,y6,y7⟩
  all_goals simp [uR,stage,Audit.A4800.pass,prefer,lowerFirst,raised,extendR,border,sideways,
    incomparable,htop.not_ge,Ne.symm hne, *]
  all_goals first
    | exact (ht.unit _ (by assumption)).symm
    | exact (ht.right (by assumption)).symm
    | exact le_trans x2 y2
    | exact le_trans y2 x2

theorem solution : Audit.A4800.claim_48 ↔ Audit.A4800s48.claim_1 := by
  constructor
  · intro h L inst bounds e T R lo hi t r up sep witness u
    have m := interior.mpr ⟨lo,hi⟩
    have ht : Neutral (Low e) e T :=
      (as_interval bot_le (Low e) (by ext x; simp [Low]) rfl).mpr t
    have hr : Rising Set.univ R := as_rising.mpr ⟨r,up⟩
    apply h L e m (fun x hx y => sep x y hx) witness T R ht hr
    rwa [forms_agree m ht hr,as_uni]
  · intro h L inst bounds e mid sep witness T R ht hr u
    have t : intervalNorm ⊥ e T :=
      (as_interval bot_le (Low e) (by ext x; simp [Low]) rfl).mp ht
    rw [forms_agree mid ht hr,as_uni] at u
    exact h L e T R (interior.mp mid).1 (interior.mp mid).2 t
      (as_rising.mp hr).1 (as_rising.mp hr).2 (fun x y hx => sep x hx y) witness u

end Sub.S7565
