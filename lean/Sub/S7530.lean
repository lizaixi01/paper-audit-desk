import Mathlib
import Audit.A4765
import Audit.A4765s38

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7530

open Audit.A4765 Audit.A4765s38

theorem lowMeet (x y : D3) :
    localInd (⟨0⟩ : D3) ⟨2⟩ lowMap x y = lowMap x ⊓ lowMap y := by
  let S := Set.Icc (⟨0⟩ : D3) ⟨2⟩
  have chain : ∀ i j : Fin 10,
      heThree.le (lowMap ⟨i⟩).id (lowMap ⟨j⟩).id ∨
      heThree.le (lowMap ⟨j⟩).id (lowMap ⟨i⟩).id := by decide +kernel
  have mem (v : D3) : lowMap v ∈ lowMap '' S := by
    have test : ∀ i : Fin 10, ∃ j : Fin 10, (heThree.le 0 j ∧ heThree.le j 2) ∧
        (lowMap ⟨j⟩).id = (lowMap ⟨i⟩).id := by decide +kernel
    obtain ⟨j,h,e⟩ := test v.id
    exact ⟨⟨j⟩, h, dot_inj e⟩
  have hin : lowMap x ⊓ lowMap y ∈ lowMap '' S := by
    rcases chain x.id y.id with h|h
    · rw [inf_eq_left.mpr (show lowMap x ≤ lowMap y from h)]
      exact mem x
    · rw [inf_eq_right.mpr (show lowMap y ≤ lowMap x from h)]
      exact mem y
  unfold localInd localMeet
  exact le_antisymm (sSup_le (fun _ h => h.2)) (le_sSup ⟨hin,Set.mem_Iic.mpr le_rfl⟩)

set_option synthInstance.maxSize 4096 in
theorem evaluation : ∀ i j : Fin 10,
    (digitPair 6 9 i j → constructed i j = heThree.m i j) ∧
    (digitPair 2 6 i j → constructed i j = 2) ∧
    (digitPair 0 2 i j → constructed i j = heThree.m (lowMap ⟨i⟩).id (lowMap ⟨j⟩).id) ∧
    (¬digitPair 6 9 i j → ¬digitPair 2 6 i j → ¬digitPair 0 2 i j →
      constructed i j = heThree.m i j) := by
  unfold digitPair
  decide +kernel

theorem inside_digit (a b : Fin 10) (x y : D3) :
    inside (⟨a⟩ : D3) ⟨b⟩ x y ↔ digitPair a b x.id y.id := by
  unfold inside digitPair
  simp only [Set.mem_Ioc, lt_iff_le_not_ge]
  rfl

theorem solution : Audit.A4765.claim_38 ↔ Audit.A4765s38.claim_1 := by
  constructor
  · intro h i j
    obtain ⟨hu,hm,hl,ho⟩ := h ⟨i⟩ ⟨j⟩
    obtain ⟨eu,em,el,eo⟩ := evaluation i j
    by_cases u : digitPair 6 9 i j
    · exact (congrArg Dot.id (hu ((inside_digit _ _ _ _).mpr u))).trans (eu u).symm
    by_cases m : digitPair 2 6 i j
    · exact (congrArg Dot.id (hm 0 le_rfl ((inside_digit _ _ _ _).mpr m))).trans (em m).symm
    by_cases l : digitPair 0 2 i j
    · have hx : table7 ⟨i⟩ ⟨j⟩ = localInd (⟨0⟩ : D3) ⟨2⟩ lowMap ⟨i⟩ ⟨j⟩ :=
        hl 0 le_rfl ((inside_digit 0 2 _ _).mpr l)
      rw [lowMeet] at hx
      exact (congrArg Dot.id hx).trans (el l).symm
    have e := ho (fun t => u ((inside_digit 6 9 _ _).mp t))
      (fun k hk t => m ((inside_digit 2 6 _ _).mp t))
      (by
        intro k hk t
        have : k = 0 := Nat.eq_zero_of_le_zero hk
        subst k
        exact l ((inside_digit 0 2 _ _).mp t))
    exact (congrArg Dot.id e).trans (eo u m l).symm
  · intro h x y
    obtain ⟨eu,em,el,eo⟩ := evaluation x.id y.id
    have he : (table7 x y).id = constructed x.id y.id := h _ _
    refine ⟨fun t => dot_inj (he.trans (eu ((inside_digit 6 9 x y).mp t))), ?_, ?_, ?_⟩
    · intro k _ t
      exact dot_inj (he.trans (em ((inside_digit 2 6 x y).mp t)))
    · intro k hk t
      have : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      change table7 x y = localInd (⟨0⟩ : D3) ⟨2⟩ lowMap x y
      rw [lowMeet]
      exact dot_inj (he.trans (el ((inside_digit 0 2 x y).mp t)))
    · intro u m l
      exact dot_inj (he.trans (eo (fun t => u ((inside_digit 6 9 x y).mpr t))
        (fun t => m 0 le_rfl ((inside_digit 2 6 x y).mpr t))
        (fun t => l 0 le_rfl ((inside_digit 0 2 x y).mpr t))))

end Sub.S7530
