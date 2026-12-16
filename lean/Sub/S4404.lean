import Mathlib
import Audit.A4346
import Audit.A4346s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4404

open Audit.A4346

theorem rooted_iff {n : ℕ} (F : Fam n) (A : Cube n) (i : Fin n) :
    Audit.A4346.RootedIn F A i ↔ Audit.A4346s20.rootedIn F i A := by
  constructor
  · rintro ⟨hi, h⟩
    exact ⟨hi, fun B hB hs => h B hs hB⟩
  · rintro ⟨hi, h⟩
    exact ⟨hi, fun B hs hB => h B hB hs⟩

theorem simply_rooted_iff {n : ℕ} (F : Fam n) :
    Audit.A4346.SimplyRooted F ↔ Audit.A4346s20.simplyRooted F := by
  constructor
  · intro h A hA
    obtain ⟨i, hi⟩ := h A hA
    exact ⟨i, hi.1, (rooted_iff F A i).mp hi⟩
  · intro h A hA
    obtain ⟨i, hi, hr⟩ := h A hA
    exact ⟨i, (rooted_iff F A i).mpr hr⟩

theorem uniquely_rooted_iff {n : ℕ} (F : Fam n) (A : Cube n) :
    (∃! i, Audit.A4346.RootedIn F A i) ↔ Audit.A4346s20.uniquelyRooted F A := by
  constructor
  · rintro ⟨i, hi, hu⟩
    refine ⟨i, hi.1, (rooted_iff F A i).mp hi, ?_⟩
    intro j _ hj
    exact hu j ((rooted_iff F A j).mpr hj)
  · rintro ⟨i, hi, hr, hu⟩
    refine ⟨i, (rooted_iff F A i).mpr hr, ?_⟩
    intro j hj
    exact hu j ((rooted_iff F A j).mp hj).1 ((rooted_iff F A j).mp hj)

theorem solution : Audit.A4346.claim_20 ↔ Audit.A4346s20.claim_1 := by
  classical
  constructor
  · intro h n F hF
    by_cases hn : n = 0
    · subst n
      have hFempty : F = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro A hA
        obtain ⟨i, hi⟩ := hF A hA
        exact Fin.elim0 i
      simp [hFempty]
    · have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hc := h n hn' F ((simply_rooted_iff F).mpr hF)
      simpa only [uniquely_rooted_iff] using hc
  · intro h n hn F hF
    have hc := h n F ((simply_rooted_iff F).mp hF)
    simpa only [uniquely_rooted_iff] using hc

end Sub.S4404
