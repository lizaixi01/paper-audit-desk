import Mathlib
import Audit.A3319
import Audit.A3319s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3319s7

theorem solution : Audit.A3319.claim_7 ↔ Audit.A3319s7.claim_1 := by
  constructor
  · intro hA n i K hK h2 hik
    have hAinst := hA n i K (Nat.le_trans hik (Nat.le_add_right n K))
    have hshift : n - i * K + K = n + K - i * K := by
      rw [Nat.add_comm n K, Nat.add_sub_assoc hik, Nat.add_comm]
    have hBinst := hAinst
    simp only [Audit.A3319s7.f, hshift]
    exact hBinst
  · intro hB n i K h
    by_cases h2 : 2 ≤ i * K
    · by_cases hik : i * K ≤ n
      · by_cases hK : K = Nat.ceil ((n : ℝ) ^ (2 / 3 : ℝ))
        · have hBinst := hB n i K hK h2 hik
          have hshift : n - i * K + K = n + K - i * K := by
            rw [Nat.add_comm n K, Nat.add_sub_assoc hik, Nat.add_comm]
          simp only [Audit.A3319s7.f, hshift] at hBinst
          exact hBinst
        · have hcan : i * K + (n + K - i * K) = n + K := Nat.add_sub_cancel' h
          rw [hcan]
      · have hcan : i * K + (n + K - i * K) = n + K := Nat.add_sub_cancel' h
        rw [hcan]
    · have hcan : i * K + (n + K - i * K) = n + K := Nat.add_sub_cancel' h
      rw [hcan]

end Sub.S3319s7
