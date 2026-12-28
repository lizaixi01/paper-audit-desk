import Mathlib
import Audit.A3345
import Audit.A3345s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3345s6

open Audit.A3345 Audit.A3345s6

theorem solution : Audit.A3345.claim_6 ↔ Audit.A3345s6.claim_1 := by
  have plus (m : ℕ) : 1 + jacQ ^ m ≠ 0 := by
    have inj := FaithfulSMul.algebraMap_injective (Polynomial ℚ) (RatFunc ℚ)
    intro e
    have h : (1 + Polynomial.X ^ m : Polynomial ℚ) = 0 := by
      apply inj
      simpa only [map_add, map_one, map_pow, RatFunc.algebraMap_X, map_zero, jacQ] using e
    have h' := congrArg (fun p : Polynomial ℚ => p.eval 1) h
    norm_num at h'
  have hz (k : ℕ) : jacHz (k : ℤ) = jacH k := by simp [jacHz]
  have succ (n : ℕ) : jacQ ^ ((n : ℤ) + 1) = jacQ ^ (n + 1) := by
    rw [← Int.natCast_succ, zpow_natCast]
  have hf (n k : ℕ) : jacF₂z n k = paperF2 n k := by
    unfold jacF₂z
    rw [succ, zpow_natCast, zpow_natCast, hz]
    rfl
  have hg (n k : ℕ) : jacG₂z n k = paperG2 n k := by
    unfold jacG₂z
    rw [succ, ← Int.natCast_succ, zpow_natCast, hz]
    change _ = jacG₂ n k
    unfold jacG₂ jacF₂
    rw [pow_succ (-jacQ ^ (n + 1)) k]
    simp only [div_eq_mul_inv, mul_inv_rev]
    have h := mul_inv_cancel₀ (plus k)
    linear_combination -(2 * (-jacQ ^ (n + 1)) * (-jacQ ^ (n + 1)) ^ k * jacH k *
      (jacH n)⁻¹ * (1 + jacQ ^ (n + 1))⁻¹) * h
  have hp (n k : ℕ) : jacG₂z n ((k : ℤ) - 1) = paperG2Prev n k := by
    cases k with
    | zero => simp [paperG2Prev, jacG₂z, jacHz]
    | succ k => simpa [paperG2Prev] using hg n k
  constructor
  · intro h n k hk
    simpa only [hf, hg, hp] using h n k (by omega) (by omega)
  · intro h n z hz' hle
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = (k : ℤ) := ⟨z.toNat, by omega⟩
    rw [hf, hf, hg, hp]
    exact h n k (by omega)

end Sub.S3345s6
