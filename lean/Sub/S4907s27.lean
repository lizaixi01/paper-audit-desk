import Mathlib
import Audit.A4907
import Audit.A4907s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4907s27

open scoped Classical

set_option maxHeartbeats 100000 in
private theorem below_agrees {L : Type} [Lattice L] (e : L) (T : L → L → L) :
    Audit.A4907.Neutral (Audit.A4907.Low e) e T ↔ Audit.A4907s27.rmTnorm e T := by
  unfold Audit.A4907s27.rmTnorm
  constructor
  · intro h
    refine ⟨fun x y hx hy => h.mul x hx y hy, fun x y hx hy => h.comm x hx y hy,
      fun x y z hx hy hz => h.assoc x hx y hy z hz, ?_, fun x hx => h.unit x hx⟩
    intro x y z hx hy hz hxy
    refine ⟨?_, h.inc z hz x hx y hy hxy⟩
    rw [h.comm x hx z hz, h.comm y hy z hz]
    exact h.inc z hz x hx y hy hxy
  · rintro ⟨hm,hc,ha,hi,hu⟩
    exact ⟨⟨⟨fun x hx y hy => hm x y hx hy, fun x hx y hy => hc x y hx hy,
      fun x hx y hy z hz => ha x y z hx hy hz⟩,
      fun x hx y hy z hz hyz => (hi y z x hy hz hx hyz).2⟩, le_rfl, hu⟩

private theorem interior_agrees {L : Type} [Lattice L] (d : L → L) :
    Audit.A4907.Inside d ↔ Audit.A4907s27.rmInterior d := by
  unfold Audit.A4907.Inside Audit.A4907s27.rmInterior
  exact ⟨fun h => ⟨h.ext,h.join,h.idem⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

set_option maxHeartbeats 100000 in
private theorem uninorm_agrees {L : Type} [Lattice L] (e : L) (U : L → L → L) :
    Audit.A4907.Uni e U ↔ Audit.A4907s27.rmUninorm e U := by
  unfold Audit.A4907s27.rmUninorm
  constructor
  · intro h
    have hc : ∀ x y, U x y = U y x := fun x y => h.comm x trivial y trivial
    refine ⟨hc, fun x y z => h.assoc x trivial y trivial z trivial, ?_, fun x => h.unit x trivial⟩
    intro x y z hxy
    refine ⟨?_, h.inc z trivial x trivial y trivial hxy⟩
    rw [hc x z, hc y z]
    exact h.inc z trivial x trivial y trivial hxy
  · rintro ⟨hc,ha,hi,hu⟩
    exact ⟨⟨⟨fun _ _ _ _ => trivial, fun x _ y _ => hc x y,
      fun x _ y _ z _ => ha x y z⟩, fun x _ y _ z _ hyz => (hi y z x hyz).2⟩,
      trivial, fun x _ => hu x⟩

set_option maxHeartbeats 100000 in
private theorem lift_agrees {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (i : L → L) (x : L) :
    Audit.A4907.liftAt (L := Lᵒᵈ) e id i x =
      (if e ≤ x then x else i x ⊔ (x ⊓ e)) := by
  classical
  unfold Audit.A4907.liftAt
  change (if x = ⊤ then ⊤ else (if e ≤ x then x else i x) ⊔ (x ⊓ e)) =
    (if e ≤ x then x else i x ⊔ (x ⊓ e))
  by_cases ht : x = ⊤
  · subst x
    rw [if_pos rfl, if_pos le_top]
  · rw [if_neg ht]
    by_cases h : e ≤ x
    · rw [if_pos h, if_pos h, sup_inf_self]
    · rw [if_neg h, if_neg h]

set_option maxHeartbeats 100000 in
private theorem operation_agrees {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (i : L → L) :
    Audit.A4907.normCon e T id i = Audit.A4907s27.rmProp35 e T i := by
  classical
  funext x y
  unfold Audit.A4907.normCon Audit.A4907.con Audit.A4907.merge Audit.A4907.act
    Audit.A4907s27.rmProp35 Audit.A4907s27.rmInc
  change (if x ≤ e then if y ≤ e then T x y else
       if x = e then y else Audit.A4907.liftAt (L := Lᵒᵈ) e id i y
     else if y ≤ e then if y = e then x else Audit.A4907.liftAt (L := Lᵒᵈ) e id i x
     else ⊤) = _
  rw [lift_agrees e i y, lift_agrees e i x]
  by_cases hx : x ≤ e
  · by_cases hy : y ≤ e
    · rw [if_pos hx, if_pos hy, if_pos ⟨hx,hy⟩]
    · have hnotBoth : ¬(x ≤ e ∧ y ≤ e) := fun h => hy h.2
      rw [if_pos hx, if_neg hy, if_neg hnotBoth]
      have hskip : ¬ ((e < x ∧ y ≤ e) ∨ ((¬ x ≤ e ∧ ¬ e ≤ x) ∧ y = e)) :=
        fun h => h.elim (fun h => hy h.2) (fun h => h.1.1 hx)
      rw [if_neg hskip]
      by_cases heg : e ≤ y
      · have hylt : e < y := lt_of_le_of_ne heg (fun h => hy (le_of_eq h.symm))
        rw [if_pos (Or.inl ⟨hx,hylt⟩)]
        by_cases he : x = e
        · rw [if_pos he]
        · rw [if_neg he, if_pos heg]
      · by_cases he : x = e
        · rw [if_pos he, if_pos (Or.inr ⟨he,hy,heg⟩)]
        · have hskip' : ¬ ((x ≤ e ∧ e < y) ∨ (x = e ∧ (¬ y ≤ e ∧ ¬ e ≤ y))) :=
            fun h => h.elim (fun h => heg h.2.le) (fun h => he h.1)
          have hn : ¬ ((¬ x ≤ e ∧ ¬ e ≤ x) ∧ y < e) := fun h => h.1.1 hx
          rw [if_neg he, if_neg heg, if_neg hskip', if_neg hn,
            if_pos ⟨lt_of_le_of_ne hx he,hy,heg⟩]
  · by_cases hy : y ≤ e
    · have hnotBoth : ¬(x ≤ e ∧ y ≤ e) := fun h => hx h.1
      rw [if_neg hx, if_pos hy, if_neg hnotBoth]
      by_cases heg : e ≤ x
      · have hxlt : e < x := lt_of_le_of_ne heg (fun h => hx (le_of_eq h.symm))
        rw [if_pos (Or.inl ⟨hxlt,hy⟩)]
        by_cases he : y = e
        · rw [if_pos he]
        · rw [if_neg he, if_pos heg]
      · by_cases he : y = e
        · rw [if_pos he, if_pos (Or.inr ⟨⟨hx,heg⟩,he⟩)]
        · have hskip : ¬ ((e < x ∧ y ≤ e) ∨ ((¬ x ≤ e ∧ ¬ e ≤ x) ∧ y = e)) :=
            fun h => h.elim (fun h => heg h.1.le) (fun h => he h.2)
          have hskip' : ¬ ((x ≤ e ∧ e < y) ∨ (x = e ∧ (¬ y ≤ e ∧ ¬ e ≤ y))) :=
            fun h => h.elim (fun h => hx h.1) (fun h => hx (le_of_eq h.1))
          rw [if_neg he, if_neg heg, if_neg hskip, if_neg hskip',
            if_pos ⟨⟨hx,heg⟩,lt_of_le_of_ne hy he⟩]
    · have hskip : ¬ ((e < x ∧ y ≤ e) ∨ ((¬ x ≤ e ∧ ¬ e ≤ x) ∧ y = e)) :=
        fun h => h.elim (fun h => hy h.2) (fun h => hy (le_of_eq h.2))
      have hskip' : ¬ ((x ≤ e ∧ e < y) ∨ (x = e ∧ (¬ y ≤ e ∧ ¬ e ≤ y))) :=
        fun h => h.elim (fun h => hx h.1) (fun h => hx (le_of_eq h.1))
      have hn : ¬ ((¬ x ≤ e ∧ ¬ e ≤ x) ∧ y < e) := fun h => hy h.2.le
      have hn' : ¬ (x < e ∧ (¬ y ≤ e ∧ ¬ e ≤ y)) := fun h => hx h.1.le
      have hnotBoth : ¬(x ≤ e ∧ y ≤ e) := fun h => hx h.1
      rw [if_neg hx, if_neg hy, if_neg hnotBoth, if_neg hskip,
        if_neg hskip', if_neg hn, if_neg hn']

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4907.claim_27 ↔ Audit.A4907s27.claim_1 := by
  unfold Audit.A4907.claim_27 Audit.A4907s27.claim_1 Audit.A4907.middle
    Audit.A4907.maxStar Audit.A4907s27.rmStarMax
  constructor
  · intro first L _ _ e T i hb ht hn hi
    change Audit.A4907s27.rmUninorm e (Audit.A4907s27.rmProp35 e T i) →
      Audit.A4907s27.rmUninorm e (Audit.A4907s27.rmProp35 e T i) ∧
        (∀ x y, x < e → e < y → Audit.A4907s27.rmProp35 e T i x y = y)
    intro hu'
    rw [← operation_agrees e T i, ← uninorm_agrees] at hu'
    have h := first L e ⟨bot_lt_iff_ne_bot.mpr hb, lt_top_iff_ne_top.mpr ht⟩
      T ((below_agrees e T).mpr hn) i ((interior_agrees i).mpr hi) hu'
    rw [operation_agrees, uninorm_agrees] at h
    exact h
  · intro second L _ _ e he T hn i hi hu
    have hu' := hu
    rw [operation_agrees, uninorm_agrees] at hu'
    have h := second L e T i (bot_lt_iff_ne_bot.mp he.1) (lt_top_iff_ne_top.mp he.2)
      ((below_agrees e T).mp hn) ((interior_agrees i).mp hi) hu'
    rw [operation_agrees, uninorm_agrees]
    exact h

end Sub.S4907s27
