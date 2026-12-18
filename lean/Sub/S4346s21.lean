import Audit.A4346
import Audit.A4346s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4346s21

open Finset

theorem rootBridge {n : ℕ} (F : Finset (Finset (Fin n))) :
    Audit.A4346.SimplyRooted F ↔ Audit.A4346s21.rootedFamily F := by
  unfold Audit.A4346.SimplyRooted Audit.A4346.RootedIn Audit.A4346s21.rootedFamily
  constructor
  · intro h A hA
    obtain ⟨i,hi,hroot⟩ := h A hA
    exact ⟨i,singleton_subset_iff.mpr hi,fun B hBi hBA => hroot B hBA (singleton_subset_iff.mp hBi)⟩
  · intro h A hA
    obtain ⟨i,hi,hroot⟩ := h A hA
    exact ⟨i,singleton_subset_iff.mp hi,fun B hBA hBi => hroot B (singleton_subset_iff.mpr hBi) hBA⟩

theorem rareBridge {n : ℕ} (F : Finset (Finset (Fin n))) :
    Audit.A4346.Rare F ↔ ∃ i, Audit.A4346s21.rareIn F i := by
  unfold Audit.A4346.Rare Audit.A4346.freq Audit.A4346s21.rareIn
  apply exists_congr
  intro i
  constructor
  · intro h
    have hR : ((2 * (F.filter (fun x => i ∈ x)).card : ℕ) : ℝ) ≤ (F.card : ℝ) :=
      Nat.cast_le.mpr h
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm] at hR
    exact (le_div_iff₀ (show (0 : ℝ) < 2 from zero_lt_two)).mpr hR
  · intro h
    have hR := (le_div_iff₀ (show (0 : ℝ) < 2 from zero_lt_two)).mp h
    have hcast : ((2 * (F.filter (fun x => i ∈ x)).card : ℕ) : ℝ) ≤ (F.card : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm]
      exact hR
    exact Nat.cast_le.mp hcast

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4346.claim_21 ↔ Audit.A4346s21.claim_1 := by
  unfold Audit.A4346.claim_21 Audit.A4346s21.claim_1
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun n hn F hF hsize => (rareBridge F).mp (h n hn F ((rootBridge F).mpr hF) hsize)⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun n hn F hF hsize => (rareBridge F).mpr (h n hn F ((rootBridge F).mp hF) hsize)⟩

end Sub.S4346s21
