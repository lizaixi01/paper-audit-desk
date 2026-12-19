import Mathlib
import Audit.A4480
import Audit.A4480s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4480s2

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4480.claim_2 ↔ Audit.A4480s2.claim_1 := by
  have hH : ∀ n : ℕ, Audit.A4480s2.myHarmonic n = (harmonic n : ℝ) := by
    intro n
    induction n with
    | zero =>
      simp [Audit.A4480s2.myHarmonic, harmonic_zero]
    | succ k ih =>
      have hcast : ((harmonic (k + 1) : ℚ) : ℝ)
          = (harmonic k : ℝ) + ((k : ℝ) + 1)⁻¹ := by
        rw [harmonic_succ]
        push_cast
        ring
      rw [hcast, ← ih]
      unfold Audit.A4480s2.myHarmonic
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
      push_cast
      ring
  have hseq : (fun n : ℕ => Audit.A4480s2.myHarmonic n - Real.log (n : ℝ))
      = (fun n : ℕ => (harmonic n : ℝ) - Real.log (n : ℝ)) := by
    funext n
    rw [hH n]
  have hGamma : Audit.A4480s2.myEulerGamma = Real.eulerMascheroniConstant := by
    have ht : Filter.Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log (n : ℝ))
        Filter.atTop (nhds Real.eulerMascheroniConstant) :=
      Real.tendsto_harmonic_sub_log
    have ht' : Filter.Tendsto (fun n : ℕ => Audit.A4480s2.myHarmonic n - Real.log (n : ℝ))
        Filter.atTop (nhds Real.eulerMascheroniConstant) := by
      rw [hseq]; exact ht
    exact ht'.limUnder_eq
  have hL : ∀ r : ℕ, Audit.A4480s2.myLr r
      = ((harmonic (r - 1) : ℝ) - Real.log (r : ℝ)) := by
    intro r
    simp [Audit.A4480s2.myLr, hH (r - 1)]
  constructor
  · intro h r hr
    obtain ⟨ha, hb⟩ := h r hr
    rw [hGamma, hL r]
    exact ⟨ha, hb⟩
  · intro h r hr
    obtain ⟨ha, hb⟩ := h r hr
    rw [hGamma, hL r] at ha hb
    exact ⟨ha, hb⟩

end Sub.S4480s2
