import Mathlib
import Audit.A3038
import Audit.A3038s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3038s3

theorem solution : Audit.A3038.claim_3 ↔ Audit.A3038s3.claim_1 := by
  constructor
  · intro h d hd δ hδ0 hδ1 X hXfin n hn hXcard Y hYfin hYcard r hr hrb
    classical
    have heq : (2 : ℝ) ^ (-(d + 1 : ℤ)) = 1 / (2 : ℝ) ^ ((d : ℝ) + 1) := by
      have h1 : ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
      have h2 : (-(d + 1 : ℤ)) = -(((d + 1 : ℕ) : ℤ)) := by push_cast; ring
      rw [h1, Real.rpow_natCast, h2, zpow_neg, zpow_natCast, one_div]
    have hδ1' : δ < (2 : ℝ) ^ (-(d + 1 : ℤ)) := by rw [heq]; exact hδ1
    rw [one_div] at hrb
    obtain ⟨Z, hZcard, hZmem⟩ :=
      h d hd δ hδ0 hδ1' n hn X hXcard hYfin.toFinset hYcard r hr hrb
    refine ⟨Z, hZcard, fun x hx => ?_⟩
    exact hYfin.mem_toFinset.mp (hZmem x hx)
  · intro h d hd δ hδ0 hδ1 n hn X instF instEq hXcard Y hYcard r hr hrb
    have heq : (2 : ℝ) ^ (-(d + 1 : ℤ)) = 1 / (2 : ℝ) ^ ((d : ℝ) + 1) := by
      have h1 : ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
      have h2 : (-(d + 1 : ℤ)) = -(((d + 1 : ℕ) : ℤ)) := by push_cast; ring
      rw [h1, Real.rpow_natCast, h2, zpow_neg, zpow_natCast, one_div]
    have hδ1' : δ < 1 / (2 : ℝ) ^ ((d : ℝ) + 1) := by rw [← heq]; exact hδ1
    rw [← one_div δ] at hrb
    obtain ⟨Z, hZcard, hZmem⟩ :=
      h d hd δ hδ0 hδ1' X instF n hn hXcard (↑Y : Set (∀ i, X i))
        Y.finite_toSet (by simpa using hYcard) r hr hrb
    refine ⟨Z, hZcard, fun x hx => ?_⟩
    exact Finset.mem_coe.mp (hZmem x hx)

end Sub.S3038s3
