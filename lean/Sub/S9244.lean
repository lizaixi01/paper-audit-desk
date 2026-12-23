import Mathlib
import Audit.A7667

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9244

open MeasureTheory Set
open Audit.A7667

def w532_e (r : ℝ) : ↥(univ : Set (Obs 1)) := ⟨fun _ => r, mem_univ _⟩

def w532_t : ↥(univ : Set (Obs 1)) := w532_e 0

noncomputable def w532_μ : Measure ↥(univ : Set (Obs 1)) :=
  (volume.restrict (Icc 0 1)).map w532_e

noncomputable def w532_F (w : ℝ) : Score ↥(univ : Set (Obs 1)) :=
  fun x y => if x = w532_t ∧ y = w532_e w ∧ w ≠ 0 then 1 else 0

noncomputable def w532_S : Score ↥(univ : Set (Obs 1)) :=
  fun x y => if x = w532_t ∧ y ≠ w532_t then 1 else 0

theorem w532_eq_e (y : ↥(univ : Set (Obs 1))) : y = w532_e (y.1 0) := by
  apply Subtype.ext
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rfl

theorem w532_e_inj {r s : ℝ} (h : w532_e r = w532_e s) : r = s := by
  exact congrArg (fun z : ↥(univ : Set (Obs 1)) => z.1 0) h

theorem w532_measurable_e : Measurable w532_e :=
  Measurable.subtype_mk (Measurable.of_eval fun _ => measurable_id)

theorem w532_μ_univ : w532_μ univ = 1 := by
  unfold w532_μ
  rw [Measure.map_apply w532_measurable_e MeasurableSet.univ]
  simp [Real.volume_Icc]

theorem w532_μ_singleton (z : ↥(univ : Set (Obs 1))) : w532_μ {z} = 0 := by
  unfold w532_μ
  rw [Measure.map_apply w532_measurable_e (measurableSet_singleton z)]
  have hsub : w532_e ⁻¹' {z} ⊆ {z.1 0} := by
    intro r hr
    simp only [mem_preimage, mem_singleton_iff] at hr
    simp only [mem_singleton_iff]
    exact congrArg (fun u : ↥(univ : Set (Obs 1)) => u.1 0) hr
  have hle : (volume.restrict (Icc 0 1)) (w532_e ⁻¹' {z}) ≤ volume {z.1 0} :=
    le_trans (Measure.restrict_apply_le _ _) (measure_mono hsub)
  have hvol : volume {z.1 0} = 0 := by simp
  rw [hvol] at hle
  exact le_antisymm hle bot_le

theorem w532_F_char (w : ℝ) (x y : ↥(univ : Set (Obs 1))) :
    w532_F w x y = if x = w532_t ∧ y ≠ w532_t ∧ w = y.1 0 then 1 else 0 := by
  unfold w532_F
  by_cases h : x = w532_t ∧ y ≠ w532_t ∧ w = y.1 0
  · rw [if_pos h, if_pos]
    obtain ⟨hx, hy, hw⟩ := h
    refine ⟨hx, ?_, ?_⟩
    · rw [w532_eq_e y, ← hw]
    · intro hw0
      exact hy (by rw [w532_eq_e y, ← hw, hw0]; rfl)
  · rw [if_neg h, if_neg]
    rintro ⟨hx, hy, hw⟩
    apply h
    refine ⟨hx, ?_, ?_⟩
    · rw [hy]
      intro hyt
      exact hw (w532_e_inj hyt)
    · rw [hy]
      rfl

theorem w532_scoring_F (w : ℝ) : scoring univ univ (w532_F w) := by
  intro x _
  constructor
  · by_cases hx : x = w532_t ∧ w ≠ 0
    · have hfun : w532_F w x = Set.indicator {w532_e w} 1 := by
        funext y
        simp [w532_F, hx.1, hx.2, Set.indicator_apply, eq_comm]
      rw [hfun]
      exact measurable_const.indicator (measurableSet_singleton _)
    · have hfun : w532_F w x = 0 := by
        funext y
        simp only [w532_F, Pi.zero_apply]
        split_ifs with h
        · exact absurd ⟨h.1, h.2.2⟩ hx
        · rfl
      rw [hfun]
      exact measurable_const
  · intro y _
    unfold w532_F
    split_ifs <;> norm_num

theorem w532_scoring_S : scoring univ univ w532_S := by
  intro x _
  constructor
  · by_cases hx : x = w532_t
    · have hfun : w532_S x = Set.indicator {w532_t}ᶜ 1 := by
        funext y
        simp [w532_S, hx, Set.indicator_apply]
      rw [hfun]
      exact measurable_const.indicator (measurableSet_singleton _).compl
    · have hfun : w532_S x = 0 := by
        funext y
        simp [w532_S, hx]
      rw [hfun]
      exact measurable_const
  · intro y _
    unfold w532_S
    split_ifs <;> norm_num

theorem w532_F_diag (w : ℝ) (x : ↥(univ : Set (Obs 1))) : w532_F w x x = 0 := by
  unfold w532_F
  split_ifs with h
  · exfalso
    exact h.2.2 (w532_e_inj (h.1.symm.trans h.2.1)).symm
  · rfl

theorem w532_consistent_F (w : ℝ) :
    consistent univ {w532_μ} (fun _ => {w532_t}) (w532_F w) := by
  intro μ hμ t ht x _
  rw [mem_singleton_iff] at hμ ht
  subst hμ
  subst ht
  have hrisk : risk (w532_F w) w532_μ w532_t = 0 := by
    unfold risk
    have hmeas : Measurable (fun y => ENNReal.ofReal (w532_F w w532_t y)) :=
      ENNReal.measurable_ofReal.comp ((w532_scoring_F w) w532_t (mem_univ _)).1
    rw [lintegral_eq_zero_iff hmeas]
    have hae : ∀ᵐ y ∂w532_μ, y ≠ w532_e w := by
      rw [ae_iff]
      simpa using w532_μ_singleton (w532_e w)
    filter_upwards [hae] with y hy
    simp [w532_F, hy]
  rw [hrisk]
  exact bot_le

theorem w532_measurable_F (x y : ↥(univ : Set (Obs 1))) :
    Measurable (fun w => w532_F w x y) := by
  have hfun : (fun w => w532_F w x y)
      = if x = w532_t ∧ y ≠ w532_t then Set.indicator {y.1 0} 1 else 0 := by
    funext w
    rw [w532_F_char]
    by_cases h : x = w532_t ∧ y ≠ w532_t
    · simp [h, Set.indicator_apply]
    · rw [if_neg h, if_neg (fun hc => h ⟨hc.1, hc.2.1⟩)]
      rfl
  rw [hfun]
  split_ifs
  · exact measurable_const.indicator (measurableSet_singleton _)
  · exact measurable_const

theorem w532_integral_id (x y : ↥(univ : Set (Obs 1))) :
    ENNReal.ofReal (w532_S x y)
      = ∫⁻ w, ENNReal.ofReal (w532_F w x y) ∂Measure.count := by
  by_cases h : x = w532_t ∧ y ≠ w532_t
  · have hfun : (fun w => ENNReal.ofReal (w532_F w x y))
        = Set.indicator {y.1 0} 1 := by
      funext w
      rw [w532_F_char]
      by_cases hw : w = y.1 0 <;> simp [h, hw, Set.indicator_apply]
    rw [hfun, lintegral_indicator_one (measurableSet_singleton _),
      Measure.count_singleton]
    simp [w532_S, h]
  · have hfun : (fun w => ENNReal.ofReal (w532_F w x y)) = fun _ => 0 := by
      funext w
      rw [w532_F_char, if_neg (fun hc => h ⟨hc.1, hc.2.1⟩)]
      simp
    have hS : w532_S x y = 0 := by
      unfold w532_S
      rw [if_neg h]
    rw [hfun, hS]
    simp

theorem w532_risk_S_t : risk w532_S w532_μ w532_t = 1 := by
  unfold risk
  have hfun : (fun y => ENNReal.ofReal (w532_S w532_t y))
      = Set.indicator {w532_t}ᶜ 1 := by
    funext y
    by_cases hy : y = w532_t <;> simp [w532_S, hy, Set.indicator_apply]
  rw [hfun, lintegral_indicator_one (measurableSet_singleton _).compl,
    measure_compl (measurableSet_singleton _)
      (by simp [w532_μ_singleton]), w532_μ_univ, w532_μ_singleton]
  simp

theorem w532_risk_S_e1 : risk w532_S w532_μ (w532_e 1) = 0 := by
  have hne : w532_e 1 ≠ w532_t := by
    intro h
    have := w532_e_inj h
    norm_num at this
  simp [risk, w532_S, hne]

theorem refute_claim_2 : ¬ Audit.A7667.claim_2 := by
  intro h
  have hcons := h 1 univ {w532_μ} (fun _ => {w532_t})
    (by
      intro μ hμ
      rw [mem_singleton_iff] at hμ
      subst hμ
      exact ⟨w532_μ_univ⟩)
    (by
      intro μ _
      constructor
      · exact ⟨w532_t, mem_singleton w532_t⟩
      · intro z hz
        exact mem_univ z)
    ℝ Measure.count w532_F
    (fun w => ⟨w532_scoring_F w, w532_F_diag w, w532_consistent_F w⟩)
    w532_measurable_F
    w532_S w532_scoring_S w532_integral_id
  have hle := hcons w532_μ (mem_singleton w532_μ) w532_t
    (mem_singleton w532_t) (w532_e 1) (mem_univ _)
  rw [w532_risk_S_t, w532_risk_S_e1] at hle
  simp at hle

end Sub.S9244
