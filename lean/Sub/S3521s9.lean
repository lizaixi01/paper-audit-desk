import Mathlib
import Audit.A3521
import Audit.A3521s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3521s9

open Audit.A3521 Audit.A3521s9

variable {n : ℕ}

private def same (x y z : Fin n → Bool) : Prop :=
  ((fun i => x i && y i) = (fun i => x i && z i)) ∧
    ((fun i => x i && y i) = (fun i => y i && z i))

private def bound (x y z : Fin n → Bool) : Prop :=
  ∀ i, (x i && y i) ≤ z i ∧ (x i && z i) ≤ y i ∧ (y i && z i) ≤ x i

private theorem coord (x y z : Fin n → Bool) :
    HasCoordinateWithTwoOnesAndOneZero x y z ↔ ¬ bound x y z := by
  unfold HasCoordinateWithTwoOnesAndOneZero bound
  rw [not_forall]
  apply exists_congr
  intro i
  cases x i <;> cases y i <;> cases z i <;> decide

private theorem indInj : Function.Injective (indicatorVector (n := n)) := by
  intro A B h
  ext i
  have w := congrFun h i
  simpa [indicatorVector] using w

private theorem decode (A B C : Finset (Fin n)) :
    pairwiseMeetEqual A B C ↔
      same (indicatorVector A) (indicatorVector B) (indicatorVector C) := by
  have f (D E : Finset (Fin n)) :
      (fun i => indicatorVector D i && indicatorVector E i) = indicatorVector (D ∩ E) := by
    funext i
    simp [indicatorVector]
  unfold same pairwiseMeetEqual
  rw [f, f, f, indInj.eq_iff, indInj.eq_iff]
  exact ⟨fun h => ⟨h.1, h.1.trans h.2⟩, fun h => ⟨h.1, h.1.symm.trans h.2⟩⟩

private theorem triple (A B C : Finset (Fin n)) (h : ¬ pairwiseMeetEqual A B C) :
    IsSunflowerFree3 ({A,B,C} : Set (Finset (Fin n))) := by
  unfold IsSunflowerFree3
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro D (rfl|rfl|rfl) E (rfl|rfl|rfl) F (rfl|rfl|rfl) h₁ h₂ h₃ h₄ <;>
    first | contradiction | (apply h; unfold pairwiseMeetEqual at *; grind [Finset.inter_comm])

private def supportOf (x : Fin n → Bool) := Finset.univ.filter fun i => x i = true

private theorem recover (x : Fin n → Bool) : indicatorVector (supportOf x) = x := by
  funext i
  simp [supportOf, indicatorVector]

private theorem localImp : ∀ a b c : Bool,
    ((a && b) = (a && c) ∧ (a && b) = (b && c)) →
    (a && b) ≤ c ∧ (a && c) ≤ b ∧ (b && c) ≤ a := by decide

private theorem tied : ∀ a b c : Bool,
    (a = b ∨ a = c ∨ b = c) →
    ((a && b) ≤ c ∧ (a && c) ≤ b ∧ (b && c) ≤ a) →
    (a && b) = (a && c) ∧ (a && b) = (b && c) := by decide

theorem solution : Audit.A3521.claim_9 ↔ Audit.A3521s9.claim_1 := by
  constructor
  · rintro h n F hf x y z ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩ ⟨C,hC,rfl⟩ h₁ h₂ h₃
    rw [coord]
    intro b
    apply hf A hA B hB C hC (fun e => h₁ (congrArg indicatorVector e))
      (fun e => h₂ (congrArg indicatorVector e)) (fun e => h₃ (congrArg indicatorVector e))
    exact (decode A B C).mpr ((h n _ _ _).mpr b)
  · intro h n x y z
    change same x y z ↔ bound x y z
    constructor
    · rintro ⟨f,g⟩ i
      exact localImp _ _ _ ⟨congrFun f i, congrFun g i⟩
    intro hb
    by_cases t : x = y ∨ x = z ∨ y = z
    · have u (i : Fin n) := tied (x i) (y i) (z i) (by
        rcases t with rfl|rfl|rfl <;> simp) (hb i)
      exact ⟨funext fun i => (u i).1, funext fun i => (u i).2⟩
    push Not at t
    by_contra neq
    have w : ¬ pairwiseMeetEqual (supportOf x) (supportOf y) (supportOf z) := by
      rw [decode, recover, recover, recover]
      exact neq
    have hw := h n _ (triple _ _ _ w) x y z
      ⟨supportOf x, by simp, (recover x).symm⟩
      ⟨supportOf y, by simp, (recover y).symm⟩
      ⟨supportOf z, by simp, (recover z).symm⟩ t.1 t.2.1 t.2.2
    exact (coord x y z).mp hw hb

end Sub.S3521s9
