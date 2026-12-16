import Audit.A4907
import Audit.A4907s28
import Mathlib.Order.Interval.Set.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5024

open Audit.A4907 Audit.A4907s28
open scoped Classical

variable {L : Type} [Lattice L] {e : L} {T U : Bin L} {d : L → L}

-- Commutativity transports monotonicity in the second argument to the first.
theorem intervalCompat : Neutral (Low e) e T ↔ rmTnorm e T := by
  constructor
  · intro h
    refine ⟨fun x y hx hy => h.mul x hx y hy,
      fun x y hx hy => h.comm x hx y hy,
      fun x y z hx hy hz => h.assoc x hx y hy z hz, ?_, fun x hx => h.unit x hx⟩
    intro x y z hx hy hz hxy
    have hzxy := h.inc z hz x hx y hy hxy
    exact ⟨by rw [h.comm x hx z hz, h.comm y hy z hz]; exact hzxy, hzxy⟩
  · rintro ⟨mul, comm, assoc, inc, unit⟩
    exact ⟨⟨⟨fun x hx y hy => mul x y hx hy, fun x hx y hy => comm x y hx hy,
      fun x hx y hy z hz => assoc x y z hx hy hz⟩,
      fun z hz x hx y hy hxy => (inc x y z hx hy hz hxy).2⟩, le_rfl, unit⟩

theorem allCompat : Uni e U ↔ rmUninorm e U := by
  unfold Uni
  constructor
  · intro h
    refine ⟨fun x y => h.comm x trivial y trivial,
      fun x y z => h.assoc x trivial y trivial z trivial, ?_, fun x => h.unit x trivial⟩
    intro x y z hxy
    have hzxy := h.inc z trivial x trivial y trivial hxy
    exact ⟨by
      rw [h.comm x trivial z trivial, h.comm y trivial z trivial]
      exact hzxy, hzxy⟩
  · rintro ⟨comm, assoc, inc, unit⟩
    exact ⟨⟨⟨fun _ _ _ _ => trivial, fun x _ y _ => comm x y,
      fun x _ y _ z _ => assoc x y z⟩,
      fun z _ x _ y _ hxy => (inc x y z hxy).2⟩, trivial, fun x _ => unit x⟩

theorem insideCompat : Inside d ↔ rmInterior d :=
  ⟨fun h => ⟨h.ext, h.join, h.idem⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem zonesCompat : (maxZone e U ∨ minReverse e U) ↔ (rmMax e U ∨ rmRevMin e U) :=
  or_congr (and_congr allCompat Iff.rfl) (and_congr allCompat Iff.rfl)

variable [BoundedOrder L]

-- In the dual lift the upper branch with identity interior returns x, even at top.
theorem liftCompat (e : L) (d : L → L) (x : L) :
    liftAt (L := Lᵒᵈ) e id d x = (if e ≤ x then x else d x ⊔ (x ⊓ e) : L) := by
  change (if x = ⊤ then ⊤ else (if e ≤ x then x else d x) ⊔ (x ⊓ e)) = _
  by_cases h : x = ⊤
  · subst x
    simp
  · by_cases hx : e ≤ x <;> simp [h, hx]

theorem opCompat (e : L) (T : Bin L) (d : L → L) :
    normCon e T id d = rmProp35 e T d := by
  funext x y
  change (if x ≤ e then
            (if y ≤ e then T x y else if x = e then y else liftAt (L := Lᵒᵈ) e id d y)
          else if y ≤ e then
            (if y = e then x else liftAt (L := Lᵒᵈ) e id d x)
          else ⊤) = _
  rw [liftCompat, liftCompat]
  by_cases hx : x ≤ e
  · by_cases hy : y ≤ e
    · simp [hx, hy, rmProp35]
    · by_cases ey : e ≤ y
      · simp [rmProp35, hx, hy, ey, lt_of_le_not_ge ey hy, rmInc, not_lt_of_ge hx]
      · rcases hx.eq_or_lt with rfl | hx'
        · simp [rmProp35, hy, ey, rmInc]
        · simp [rmProp35, hx, hx', hx'.ne, hy, ey, rmInc, not_lt_of_ge hx, mt le_of_lt ey]
  · by_cases hy : y ≤ e
    · by_cases ex : e ≤ x
      · simp [rmProp35, hx, hy, ex, lt_of_le_not_ge ex hx]
      · rcases hy.eq_or_lt with rfl | hy'
        · simp [rmProp35, hx, ex, rmInc]
        · simp [rmProp35, hx, hy, hy', hy'.ne, ex, rmInc, mt le_of_lt ex]
    · simp [rmProp35, hx, hy, mt le_of_lt hx, mt le_of_lt hy,
        ne_of_not_le hx, ne_of_not_le hy]

theorem solution : Audit.A4907.claim_28 ↔ Audit.A4907s28.claim_1 := by
  constructor
  · intro original K _ _ a P i hb ht hP hi U hu
    have hm : middle a := ⟨lt_of_le_of_ne bot_le hb.symm, lt_of_le_of_ne le_top ht⟩
    have h := original K a hm P (intervalCompat.mpr hP) i (insideCompat.mpr hi)
    rw [opCompat] at h
    exact fun hz => h (allCompat.mpr hu) (zonesCompat.mpr hz)
  · intro blind K _ _ a hm P hP i hi hu
    have h := blind K a P i hm.1.ne' hm.2.ne (intervalCompat.mp hP) (insideCompat.mp hi)
    rw [opCompat] at hu ⊢
    exact fun hz => h (allCompat.mp hu) (zonesCompat.mp hz)

end Sub.S5024
