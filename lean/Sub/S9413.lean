import Mathlib
import Audit.A7667

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9413

open Audit.A7667 MeasureTheory Set

theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  have hatomic : atomicLaws {0} ⊆ laws {0} := by
    intro μ hμ
    obtain ⟨hprob, K, -, hK, hae⟩ := hμ
    exact ⟨hprob, hae.mono fun y hy => hK hy⟩
  have hnot := h {0} (1 / 2) ⟨convex_singleton 0, ⟨0, rfl⟩⟩ (by norm_num)
    (by norm_num) (laws {0}) (fun μ hμ => hμ) (Or.inl hatomic)
  apply hnot
  have htail : ∀ μ ∈ laws {0}, (0 : ℝ) ∈ tailMean (1 / 2) μ ∧
      ∀ v ∈ tailMean (1 / 2) μ, v = 0 := by
    intro μ hμ
    obtain ⟨hprob, hae⟩ := hμ
    have hae0 : ∀ᵐ y ∂μ, y = 0 := hae.mono fun y hy => hy
    have hnull : μ {y : ℝ | y ∉ ({0} : Set ℝ)} = 0 := ae_iff.mp hae
    have hreal0 : ∀ s : Set ℝ, (∀ y ∈ s, y ≠ 0) → μ.real s = 0 := by
      intro s hs
      have h0 : μ s = 0 := measure_mono_null (fun y hy => hs y hy) hnull
      rw [Measure.real_def, h0]
      simp
    have hreal1 : ∀ s : Set ℝ, MeasurableSet s → (0 : ℝ) ∈ s → μ.real s = 1 := by
      intro s hsmeas hs0
      have hcompl : μ sᶜ = 0 :=
        measure_mono_null (show sᶜ ⊆ {y : ℝ | y ∉ ({0} : Set ℝ)} from fun y hy hy0 => hy (by have hy00 : y = 0 := hy0; rw [hy00]; exact hs0)) hnull
      have hadd := measure_add_measure_compl (μ := μ) hsmeas
      rw [hcompl, add_zero, measure_univ] at hadd
      rw [Measure.real_def, hadd]
      simp
    have hint : Integrable (fun y : ℝ => max (y - 0) 0) μ := by
      refine (integrable_zero ℝ ℝ μ).congr ?_
      exact hae0.mono fun y hy => by rw [hy]; simp
    have hae_eq : (fun y : ℝ => max (y - 0) 0) =ᵐ[μ] fun _ => (0 : ℝ) :=
      hae0.mono fun y hy => by rw [hy]; simp
    have hint0 : (∫ y : ℝ, max (y - 0) 0 ∂μ) = 0 := by
      rw [integral_congr_ae hae_eq]
      simp
    have hquant0 : (0 : ℝ) ∈ quantiles (1 / 2) μ := by
      refine ⟨?_, ?_⟩
      · rw [hreal0 (Iio 0) (fun y hy => ne_of_lt hy)]
        norm_num
      · rw [hreal1 (Iic 0) measurableSet_Iic (by simp)]
        norm_num
    constructor
    · exact ⟨0, hquant0, hint, by
        have hnorm : (∫ y : ℝ, max y 0 ∂μ) = 0 := by simpa using hint0
        simp [hnorm]⟩
    · intro v hv
      obtain ⟨t, ht, -, hv⟩ := hv
      obtain ⟨ht1, ht2⟩ := ht
      have ht0 : t = 0 := by
        rcases lt_trichotomy t 0 with hlt | heq | hgt
        · have h0 : μ.real (Iic t) = 0 :=
            hreal0 (Iic t) (fun y hy => ne_of_lt (lt_of_le_of_lt hy hlt))
          rw [h0] at ht2
          norm_num at ht2
        · exact heq
        · have h1 : μ.real (Iio t) = 1 :=
            hreal1 (Iio t) measurableSet_Iio hgt
          rw [h1] at ht1
          norm_num at ht1
      rw [hv, ht0, hint0]
      norm_num
  refine ⟨?_, fun _ _ => 0, ?_, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨h0mem, h0only⟩ := htail μ hμ
    exact ⟨⟨0, h0mem⟩, fun v hv => by simp [h0only v hv]⟩
  · intro x _
    exact ⟨measurable_const, fun y _ => le_refl 0⟩
  · intro μ _ t _ x _
    simp [risk]
  · intro μ hμ t _ x hx _
    have hx0 : x = 0 := hx
    rw [hx0]
    exact (htail μ hμ).1

end Sub.S9413
