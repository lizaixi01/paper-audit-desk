import Mathlib
import Audit.A3633
import Audit.A3633s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3633s26

theorem solution : Audit.A3633.claim_26 ↔ Audit.A3633s26.claim_1 := by
  constructor
  · intro hA
    intro X D D' D'' μ₁ μ₂ τ₁ τ₂ τ hD hD' hD'' hs1 hs2 hs3 hs4 hτle1 hτle2 hτpos hτle hμ1 hμ2 lam hlam
    have hprob : Audit.A3633.IsProb (fun _ : Unit => (1 : ℝ)) :=
      ⟨fun _ => by norm_num, by simp⟩
    have hpos : Audit.A3633.PosSupport (fun _ : Unit => (1 : ℝ)) :=
      fun _ => by norm_num
    have hKL : Audit.A3633.KLd (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ)) = 0 := by
      simp [Audit.A3633.KLd]
    have hsub : Audit.A3633.DsubGd (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ)) 0 (1 / 4 : ℝ) := by
      constructor
      · rw [hKL]
      · intro l
        have hsum : (∑ a : Unit, (1 : ℝ) * Real.exp (l * (Real.log ((1 : ℝ) / 1) - Audit.A3633.KLd (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ))))) = 1 := by
          rw [hKL]
          simp
        rw [hsum]
        exact Real.one_le_exp_iff.mpr (by positivity)
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlam1 : |(1 / 8 : ℝ)| < 1 / (8 * Real.sqrt (1 / 4 : ℝ)) := by
      rw [hsqrt]
      norm_num
    have hle := (hA (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ))
      0 (1 / 4 : ℝ) 0 (1 / 4 : ℝ) (1 / 4 : ℝ) (1 / 8 : ℝ) hprob hprob hprob hpos hpos hpos
      (by norm_num) (by norm_num) (le_refl _) (le_refl _) (by norm_num) (le_refl _)
      (by norm_num) (by norm_num) hlam1 hsub hsub hsub hsub).2
    have hrpos : 0 < ((1 / 4 : ℝ) ^ ((5 : ℝ) / 2)) * (1 / 8 : ℝ) ^ 2 :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
    nlinarith [hle, hrpos]
  · intro hB
    intro α _ D D' D'' μ₁ τ₁ μ₂ τ₂ τ lam hD hD' hD'' hp1 hp2 hp3 hτ1nn hτ2nn hτ1le hτ2le hτpos hτle hμ1 hμ2 hlam hsub1 hsub2 hsub3 hsub4
    have hprob : Audit.A3633s26.paperProb (ULift Unit) (fun _ : ULift Unit => (1 : ℝ)) :=
      ⟨fun _ => by norm_num, by simp⟩
    have hKL : Audit.A3633s26.paperKL (ULift Unit) (fun _ : ULift Unit => (1 : ℝ)) (fun _ : ULift Unit => (1 : ℝ)) = 0 := by
      simp [Audit.A3633s26.paperKL, Audit.A3633s26.paperLoss]
    have hsubg0 : Audit.A3633s26.paperSubgaussian (ULift Unit) (fun _ : ULift Unit => (1 : ℝ))
        (fun x => Audit.A3633s26.paperLoss (ULift Unit) (fun _ : ULift Unit => (1 : ℝ)) (fun _ : ULift Unit => (1 : ℝ)) x -
          Audit.A3633s26.paperKL (ULift Unit) (fun _ : ULift Unit => (1 : ℝ)) (fun _ : ULift Unit => (1 : ℝ))) 0 := by
      constructor
      · norm_num
      · intro l
        have hsum : (∑' x : ULift Unit, (1 : ℝ) * Real.exp (l * (Audit.A3633s26.paperLoss (ULift Unit) (fun _ : ULift Unit => (1 : ℝ)) (fun _ : ULift Unit => (1 : ℝ)) x -
            Audit.A3633s26.paperKL (ULift Unit) (fun _ : ULift Unit => (1 : ℝ)) (fun _ : ULift Unit => (1 : ℝ))))) = 1 := by
          rw [hKL]
          simp [Audit.A3633s26.paperLoss]
        rw [hsum]
        exact Real.one_le_exp_iff.mpr (by positivity)
    have hsubG : Audit.A3633s26.paperDsubG (ULift Unit) (fun _ : ULift Unit => (1 : ℝ)) (fun _ : ULift Unit => (1 : ℝ)) 0 (1 / 4 : ℝ) := by
      refine ⟨fun x => by simp, by rw [hKL], ⟨0, hsubg0⟩, ?_⟩
      unfold Audit.A3633s26.paperStandard
      exact le_trans (csInf_le ⟨0, fun σ hσ => hσ.1⟩ hsubg0) (by norm_num)
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlam1 : |(1 / 8 : ℝ)| < 1 / (8 * Real.sqrt (1 / 4 : ℝ)) := by
      rw [hsqrt]
      norm_num
    have hle := (hB (ULift Unit) (fun _ : ULift Unit => (1 : ℝ)) (fun _ : ULift Unit => (1 : ℝ)) (fun _ : ULift Unit => (1 : ℝ))
      0 0 (1 / 4 : ℝ) (1 / 4 : ℝ) (1 / 4 : ℝ) hprob hprob hprob hsubG hsubG hsubG hsubG
      (le_refl _) (le_refl _) (by norm_num) (le_refl _) (by norm_num) (by norm_num)
      (1 / 8 : ℝ) hlam1).2
    have hrpos : 0 < (Real.rpow (1 / 4 : ℝ) (2.5 : ℝ)) * (1 / 8 : ℝ) ^ 2 :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
    nlinarith [hle, hrpos]

end Sub.S3633s26
