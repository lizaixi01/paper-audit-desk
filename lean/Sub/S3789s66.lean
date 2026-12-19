import Mathlib
import Audit.A3789
import Audit.A3789s66

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3789s66

set_option maxHeartbeats 100000 in
theorem step_iff (r s : ℕ →₀ ℚ) : Audit.A3789s66.rhoStep r s ↔ Audit.A3789.nonnegLaw r ∧ Audit.A3789.peel r s := by
  unfold Audit.A3789s66.rhoStep Audit.A3789.nonnegLaw Audit.A3789.peel
  constructor
  · rintro ⟨hr, h, hdisj⟩
    let a := (r.support.erase 0).min' h
    let b := (r.support.erase 0).max' h
    have ha : a ∈ r.support.erase 0 := Finset.min'_mem _ _
    have hb : b ∈ r.support.erase 0 := Finset.max'_mem _ _
    refine ⟨hr, a, b, ⟨ha, hb, ?_⟩, ?_⟩
    · intro i hi
      exact ⟨Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩
    · simpa only [Audit.A3789.takeSmall, Audit.A3789.takeLarge, Finsupp.smul_single_one] using hdisj
  · rintro ⟨hr, a, b, ⟨ha, hb, hab⟩, hdisj⟩
    let h : (r.support.erase 0).Nonempty := ⟨a, ha⟩
    have hmin : (r.support.erase 0).min' h = a :=
      (Finset.min'_eq_iff _ _ _).mpr ⟨ha, fun i hi => (hab i hi).1⟩
    have hmax : (r.support.erase 0).max' h = b :=
      (Finset.max'_eq_iff _ _ _).mpr ⟨hb, fun i hi => (hab i hi).2⟩
    refine ⟨hr, h, ?_⟩
    dsimp only
    rw [hmin, hmax]
    simpa only [Audit.A3789.takeSmall, Audit.A3789.takeLarge, Finsupp.smul_single_one] using hdisj

set_option maxHeartbeats 100000 in
theorem relation_eq : (fun r s => Audit.A3789s66.rhoStep r s ∧ ∀ i, 0 ≤ s i) =
    (fun r s => Audit.A3789.nonnegLaw r ∧ Audit.A3789.peel r s ∧ Audit.A3789.nonnegLaw s) := by
  funext r s
  apply propext
  rw [step_iff, and_assoc]
  rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3789.claim_66 ↔ Audit.A3789s66.claim_1 := by
  unfold Audit.A3789.claim_66 Audit.A3789s66.claim_1
  rw [relation_eq]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro r s hs
      obtain ⟨hr, hp⟩ := (step_iff r s).mp hs
      exact (h r hr).1 s hp
    · intro r hr
      exact (h r hr).2
  · rintro ⟨hshrink, hterm⟩ r hr
    exact ⟨fun s hp => hshrink r s ((step_iff r s).mpr ⟨hr, hp⟩), hterm r hr⟩

end Sub.S3789s66
