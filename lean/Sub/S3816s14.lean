import Mathlib
import Audit.A3816
import Audit.A3816s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s14

theorem solution : Audit.A3816.claim_14 ↔ Audit.A3816s14.claim_1 := by
  unfold Audit.A3816.claim_14 Audit.A3816.hlPrintedHomogenizationEquiv Audit.A3816s14.claim_1
  constructor
  · intro h
    have hiff := h.1 1 1 (fun _ _ _ => (0 : ℚ)) (fun _ _ => (1 : ℚ)) (fun _ => (-2 : ℚ))
    have hhom := hiff.mp ⟨fun _ => (2 : ℚ), fun k => by simp [Audit.A3816.hlQuad, Fin.sum_univ_one]⟩
    obtain ⟨X, z, hnz, heq, hsph⟩ := hhom
    have he := heq 0
    have hs := hsph
    simp [Audit.A3816.hlQuad, Fin.sum_univ_one] at he hs
    have hz : z = 0 := by
      by_cases hz0 : z = 0
      · exact hz0
      · have hfac : z * (X 0 - 2 * z) = 0 := by linear_combination he
        rcases mul_eq_zero.mp hfac with hzz | hxx
        · contradiction
        · have h3 : (3 : ℚ) * z ^ 2 = 0 := by linear_combination hs - (X 0 + 2 * z) * hxx
          have hz2 : z ^ 2 = 0 := by linarith
          have hze : z = 0 := by simpa using hz2
          contradiction
    have hx0 : X 0 = 0 := by
      rw [hz] at hs
      simpa using hs
    have hXzero : X = 0 := by
      funext i
      simp [Fin.fin_one_eq_zero i, hx0]
    simp [hXzero, hz] at hnz
  · intro h
    have hiff := h.1 1 1 (fun _ _ _ => (0 : ℚ)) (fun _ _ => (1 : ℚ)) (fun _ => (-2 : ℚ))
    have hhom := hiff.mp ⟨fun _ => (2 : ℚ), fun k => by simp [Audit.A3816s14.quadFormQ, Fin.sum_univ_one]⟩
    obtain ⟨X, z, hnz, heq, hsph⟩ := hhom
    have he := heq 0
    have hs := hsph
    simp [Audit.A3816s14.homogQuadFormQ, Fin.sum_univ_one] at he hs
    have hz : z = 0 := by
      by_cases hz0 : z = 0
      · exact hz0
      · have hfac : z * (X 0 - 2 * z) = 0 := by linear_combination he
        rcases mul_eq_zero.mp hfac with hzz | hxx
        · contradiction
        · have h3 : (3 : ℚ) * z ^ 2 = 0 := by linear_combination hs - (X 0 + 2 * z) * hxx
          have hz2 : z ^ 2 = 0 := by linarith
          have hze : z = 0 := by simpa using hz2
          contradiction
    have hx0 : X 0 = 0 := by
      rw [hz] at hs
      simpa using hs
    have hXzero : X = 0 := by
      funext i
      simp [Fin.fin_one_eq_zero i, hx0]
    simp [hXzero, hz] at hnz

end Sub.S3816s14
