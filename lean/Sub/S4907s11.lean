import Mathlib
import Audit.A4907
import Audit.A4907s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4907s11

open scoped Classical

set_option maxHeartbeats 100000 in
private theorem below_agrees {L : Type} [Lattice L] (e : L) (T : L → L → L) :
    Audit.A4907.Neutral (Audit.A4907.Low e) e T ↔ Audit.A4907s11.tNormBelow e T := by
  unfold Audit.A4907s11.tNormBelow
  constructor
  · intro h
    refine ⟨fun x y hx hy => h.mul x hx y hy, fun x y hx hy => h.comm x hx y hy,
      fun x y z hx hy hz => h.assoc x hx y hy z hz, ?_,
      fun x y z hx hy hz hxy => h.inc z hz x hx y hy hxy, fun x hx => h.unit x hx⟩
    intro x y z hx hy hz hxy
    rw [h.comm x hx z hz, h.comm y hy z hz]
    exact h.inc z hz x hx y hy hxy
  · rintro ⟨hm,hc,ha,_,hi,hu⟩
    exact ⟨⟨⟨fun x hx y hy => hm x y hx hy, fun x hx y hy => hc x y hx hy,
      fun x hx y hy z hz => ha x y z hx hy hz⟩,
      fun x hx y hy z hz hyz => hi y z x hy hz hx hyz⟩, le_rfl, hu⟩

private theorem interior_agrees {L : Type} [Lattice L] (d : L → L) :
    Audit.A4907.Inside d ↔ Audit.A4907s11.interiorLaws d := by
  unfold Audit.A4907.Inside Audit.A4907s11.interiorLaws
  exact ⟨fun h => ⟨h.ext,h.join,h.idem⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

set_option maxHeartbeats 100000 in
private theorem uninorm_agrees {L : Type} [Lattice L] (e : L) (U : L → L → L) :
    Audit.A4907.Uni e U ↔ Audit.A4907s11.uninormAt e U := by
  unfold Audit.A4907s11.uninormAt
  constructor
  · intro h
    have hc : ∀ x y, U x y = U y x := fun x y => h.comm x trivial y trivial
    refine ⟨hc, fun x y z => h.assoc x trivial y trivial z trivial, ?_,
      fun x y z hxy => h.inc z trivial x trivial y trivial hxy, fun x => h.unit x trivial⟩
    intro x y z hxy
    rw [hc x z, hc y z]
    exact h.inc z trivial x trivial y trivial hxy
  · rintro ⟨hc,ha,_,hi,hu⟩
    exact ⟨⟨⟨fun _ _ _ _ => trivial, fun x _ y _ => hc x y,
      fun x _ y _ z _ => ha x y z⟩, fun x _ y _ z _ hyz => hi y z x hyz⟩,
      trivial, fun x _ => hu x⟩

private theorem in_mixed {L : Type} [Lattice L] [BoundedOrder L] {e x : L}
    (hx : ¬ x ≤ e) (ht : x ≠ ⊤) : Audit.A4907s11.mixedRegion e x := by
  unfold Audit.A4907s11.mixedRegion Audit.A4907s11.incomparablePair
  by_cases he : e ≤ x
  · exact Or.inr ⟨lt_of_le_of_ne he (fun h => hx h.ge), lt_top_iff_ne_top.mpr ht⟩
  · exact Or.inl ⟨hx,he⟩

private theorem out_mixed {L : Type} [Lattice L] [BoundedOrder L] {e x : L}
    (h : Audit.A4907s11.mixedRegion e x) : ¬ x ≤ e ∧ x ≠ ⊤ := by
  unfold Audit.A4907s11.mixedRegion Audit.A4907s11.incomparablePair at h
  rcases h with ⟨hle,hge⟩ | ⟨hl,ht⟩
  · exact ⟨hle, fun htop => hge (htop.symm ▸ le_top)⟩
  · exact ⟨hl.not_ge, ne_of_lt ht⟩

set_option maxHeartbeats 100000 in
private theorem lift_agrees {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (i : L → L) (x : L) :
    Audit.A4907.liftAt (L := Lᵒᵈ) e i i x =
      (if x = ⊤ then ⊤ else i x ⊔ (x ⊓ e)) := by
  unfold Audit.A4907.liftAt
  change (if x = ⊤ then ⊤ else (if e ≤ x then i x else i x) ⊔ (x ⊓ e)) = _
  rw [ite_self]

set_option maxHeartbeats 100000 in
private theorem operation_agrees {L : Type} [Lattice L] [BoundedOrder L]
    (e : L) (T : L → L → L) (i : L → L) :
    Audit.A4907.normCon e T i i = Audit.A4907s11.construction34 e T i := by
  classical
  funext x y
  unfold Audit.A4907.normCon Audit.A4907.con Audit.A4907.merge Audit.A4907.act
    Audit.A4907s11.construction34
  change (if x ≤ e then if y ≤ e then T x y else
       if x = e then y else Audit.A4907.liftAt (L := Lᵒᵈ) e i i y
     else if y ≤ e then if y = e then x else Audit.A4907.liftAt (L := Lᵒᵈ) e i i x
     else ⊤) = _
  rw [lift_agrees e i y, lift_agrees e i x]
  by_cases hx : x ≤ e
  · by_cases hy : y ≤ e
    · rw [if_pos hx, if_pos hy, if_pos ⟨hx,hy⟩]
    · have hnotBoth : ¬(x ≤ e ∧ y ≤ e) := fun h => hy h.2
      have hn1 : ¬(Audit.A4907s11.mixedRegion e x ∧ y = e) := fun h => (out_mixed h.1).1 hx
      have hn3 : ¬(Audit.A4907s11.mixedRegion e x ∧ y < e) := fun h => (out_mixed h.1).1 hx
      rw [if_pos hx, if_neg hy, if_neg hnotBoth, if_neg hn1]
      by_cases htop : y = ⊤
      · have hn2 : ¬(x = e ∧ Audit.A4907s11.mixedRegion e y) :=
          fun h => (out_mixed h.2).2 htop
        have hn4 : ¬(x < e ∧ Audit.A4907s11.mixedRegion e y) :=
          fun h => (out_mixed h.2).2 htop
        rw [if_neg hn2, if_neg hn3, if_neg hn4]
        by_cases he : x = e
        · rw [if_pos he, htop]
        · rw [if_neg he, if_pos htop]
      · have hyreg := in_mixed hy htop
        by_cases he : x = e
        · rw [if_pos he, if_pos ⟨he,hyreg⟩]
        · have hn2 : ¬(x = e ∧ Audit.A4907s11.mixedRegion e y) := fun h => he h.1
          rw [if_neg he, if_neg htop, if_neg hn2, if_neg hn3,
            if_pos ⟨lt_of_le_of_ne hx he,hyreg⟩]
  · by_cases hy : y ≤ e
    · have hnotBoth : ¬(x ≤ e ∧ y ≤ e) := fun h => hx h.1
      have hn2 : ¬(x = e ∧ Audit.A4907s11.mixedRegion e y) := fun h => hx h.1.le
      have hn4 : ¬(x < e ∧ Audit.A4907s11.mixedRegion e y) := fun h => hx h.1.le
      rw [if_neg hx, if_pos hy, if_neg hnotBoth]
      by_cases htop : x = ⊤
      · have hn1 : ¬(Audit.A4907s11.mixedRegion e x ∧ y = e) :=
          fun h => (out_mixed h.1).2 htop
        have hn3 : ¬(Audit.A4907s11.mixedRegion e x ∧ y < e) :=
          fun h => (out_mixed h.1).2 htop
        rw [if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4]
        by_cases he : y = e
        · rw [if_pos he, htop]
        · rw [if_neg he, if_pos htop]
      · have hxreg := in_mixed hx htop
        by_cases he : y = e
        · rw [if_pos he, if_pos ⟨hxreg,he⟩]
        · have hn1 : ¬(Audit.A4907s11.mixedRegion e x ∧ y = e) := fun h => he h.2
          rw [if_neg he, if_neg htop, if_neg hn1, if_neg hn2,
            if_pos ⟨hxreg,lt_of_le_of_ne hy he⟩]
    · have hnotBoth : ¬(x ≤ e ∧ y ≤ e) := fun h => hx h.1
      have hn1 : ¬(Audit.A4907s11.mixedRegion e x ∧ y = e) := fun h => hy h.2.le
      have hn2 : ¬(x = e ∧ Audit.A4907s11.mixedRegion e y) := fun h => hx h.1.le
      have hn3 : ¬(Audit.A4907s11.mixedRegion e x ∧ y < e) := fun h => hy h.2.le
      have hn4 : ¬(x < e ∧ Audit.A4907s11.mixedRegion e y) := fun h => hx h.1.le
      rw [if_neg hx, if_neg hy, if_neg hnotBoth, if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4907.claim_11 ↔ Audit.A4907s11.claim_1 := by
  unfold Audit.A4907.claim_11 Audit.A4907s11.claim_1 Audit.A4907.middle
    Audit.A4907.sideways Audit.A4907.StrictHi Audit.A4907s11.mixedRegion
    Audit.A4907s11.incomparablePair
  constructor
  · intro first L _ _ e T i hb ht hn hi
    have h := first L e ⟨bot_lt_iff_ne_bot.mpr hb, lt_top_iff_ne_top.mpr ht⟩
      T ((below_agrees e T).mpr hn) i ((interior_agrees i).mpr hi)
    rw [operation_agrees, uninorm_agrees] at h
    exact h
  · intro second L _ _ e he T hn i hi
    rw [operation_agrees, uninorm_agrees]
    exact second L e T i (bot_lt_iff_ne_bot.mp he.1) (lt_top_iff_ne_top.mp he.2)
      ((below_agrees e T).mp hn) ((interior_agrees i).mp hi)

end Sub.S4907s11
