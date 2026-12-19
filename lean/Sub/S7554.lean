import Mathlib
import Audit.A4800
import Audit.A4800s32

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7554

open Audit.A4800 Audit.A4800s32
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

theorem not_low {L : Type} [Lattice L] (x e : L) :
    (incomparable x e ∨ e < x) ↔ ¬x ≤ e := by
  unfold incomparable
  rw [lt_iff_le_not_ge]
  tauto

theorem not_high {L : Type} [Lattice L] (x e : L) :
    (incomparable x e ∨ x < e) ↔ ¬e ≤ x := by
  unfold incomparable
  rw [lt_iff_le_not_ge]
  tauto

theorem sameD {L : Type} [Lattice L] (e a : L) (T S : Bin L) :
    printedD e a T S = disjForm e a T S := by
  funext x y
  simp only [printedD,disjForm,not_low]

theorem sameC {L : Type} [Lattice L] (e a : L) (T S : Bin L) :
    printedD (Y:=Lᵒᵈ) e a S T = conjForm e a T S := by
  refine funext (fun x : L => funext (fun y : L => ?_))
  simp only [printedD,conjForm,not_high]
  change (if e ≤ x ∧ e ≤ y then S x y else if x < e ∧ y < e then T x y
    else if ¬e ≤ x ∧ e ≤ y then x else if e ≤ x ∧ ¬e ≤ y then y
    else T (x ⊓ a) (y ⊓ a)) = _
  by_cases h : e ≤ x ∧ e ≤ y
  · simp [h,not_lt_of_ge h.1]
  · simp [h]

theorem solution : Audit.A4800.claim_32 ↔ Audit.A4800s32.claim_1 := by
  constructor
  · intro h L inst bounds e a T S l u t s
    have r := h L a e T S (interior.mpr ⟨l,u⟩) (as_uni.mpr t) (as_uni.mpr s)
    rw [sameD,sameC] at r
    exact ⟨as_uni.mp r.1,as_uni.mp r.2⟩
  · intro h L inst bounds a e T S mid t s
    have r := h L e a T S (interior.mp mid).1 (interior.mp mid).2 (as_uni.mp t) (as_uni.mp s)
    rw [sameD,sameC]
    exact ⟨as_uni.mpr r.1,as_uni.mpr r.2⟩

end Sub.S7554
