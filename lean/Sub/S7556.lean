import Mathlib
import Audit.A4800
import Audit.A4800s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7556

open Audit.A4800 Audit.A4800s33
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

theorem sameUpper {L : Type} [Lattice L] (e : L) (S : Bin L) :
    firstConstruction (Y:=Lᵒᵈ) e S = upper e S := by
  refine funext (fun x : L => funext (fun y : L => ?_))
  have hx : sideways (L:=Lᵒᵈ) e x ↔ incomparable x e := by unfold sideways incomparable; exact ⟨fun t => ⟨t.2,t.1⟩, fun t => ⟨t.2,t.1⟩⟩
  have hy : sideways (L:=Lᵒᵈ) e y ↔ incomparable y e := by unfold sideways incomparable; exact ⟨fun t => ⟨t.2,t.1⟩, fun t => ⟨t.2,t.1⟩⟩
  simp only [firstConstruction,upper,hx,hy]

  rfl

theorem lower_meet {L : Type} [Lattice L] [BoundedOrder L] (e : L) :
    intervalNorm ⊥ e (fun x y => x ⊓ y) := by
  refine ⟨fun _ hx => inf_eq_right.mpr hx.2,?_⟩
  intro x hx y hy
  exact ⟨⟨bot_le,inf_le_left.trans hx.2⟩,inf_comm _ _,
    fun z _ => ⟨fun h => inf_le_inf le_rfl h,inf_assoc _ _ _⟩⟩

theorem solution : Audit.A4800.claim_33 ↔ Audit.A4800s33.claim_1 := by
  constructor
  · intro h L inst bounds e T S l u _ hs
    have t : Neutral (High e) ⊤ S :=
      (as_interval le_top (High e) (by ext x; simp [High]) rfl).mpr hs
    have r := h L e (interior.mpr ⟨l,u⟩) S t
    rw [sameUpper] at r
    exact as_uni.mp r
  · intro h L inst bounds e m S hs
    have t : intervalNorm e ⊤ S :=
      (as_interval le_top (High e) (by ext x; simp [High]) rfl).mp hs
    rw [sameUpper]
    exact as_uni.mpr (h L e _ S (interior.mp m).1 (interior.mp m).2 (lower_meet e) t)

end Sub.S7556
