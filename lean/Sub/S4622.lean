import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Audit.A4535
import Audit.A4535s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4622

open MeasureTheory ProbabilityTheory

theorem berryBase : Audit.A4535.claim_4.{0} ↔ Audit.A4535s4.claim_1 := by
  constructor
  · intro h Ω m P hp n hn Y μ σ hσ hm hi hd hμ hv h3 j s
    have hl : ∀ i, IdentDistrib (Y i) (Y j) P P := fun i =>
      ⟨(hm i).aemeasurable, (hm j).aemeasurable, hd i j⟩
    have he : Audit.A4535.expVal P (Y j) = μ := (hμ j).2
    have hvar : Audit.A4535.pvar P (Y j) = σ ^ 2 := by
      unfold Audit.A4535.pvar
      rw [he]
      exact (hv j).2
    exact h n Ω P Y (Y j) μ σ hn hσ hi hl he hvar (h3 j) s
  · intro h n Ω m P hp Y X μ σ hn hσ hi hd he hv h3 s
    let j : Fin n := ⟨0, hn⟩
    have hm : ∀ i, AEMeasurable (Y i) P := fun i => (hd i).aemeasurable_fst
    let Z : Fin n → Ω → ℝ := fun i => (hm i).mk (Y i)
    have hz : ∀ i, Measurable (Z i) := fun i => (hm i).measurable_mk
    have ha : ∀ i, Y i =ᵐ[P] Z i := fun i => (hm i).ae_eq_mk
    have hl : ∀ i, IdentDistrib (Z i) X P P := fun i =>
      (hm i).identDistrib_mk.symm.trans (hd i)
    have hd' : ∀ i k, P.map (Z i) = P.map (Z k) :=
      fun i k => (hl i).map_eq.trans (hl k).map_eq.symm
    have hc : AEStronglyMeasurable (fun ω => X ω - μ) P :=
      ((hd j).aemeasurable_snd.sub aemeasurable_const).aestronglyMeasurable
    have hc3 : Integrable (fun ω => ‖X ω - μ‖ ^ 3) P := by
      simpa only [Real.norm_eq_abs] using h3
    have hc1 : Integrable (fun ω => X ω - μ) P := by
      apply (integrable_norm_iff hc).mp
      simpa only [pow_one] using integrable_norm_pow_of_le hc (show 1 ≤ 3 by decide) hc3
    have hx : Integrable X P := by
      exact (hc1.add (integrable_const μ)).congr (Filter.Eventually.of_forall fun ω => sub_add_cancel (X ω) μ)
    have hc2 : Integrable (fun ω => (X ω - μ) ^ 2) P := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        integrable_norm_pow_of_le hc (show 2 ≤ 3 by decide) hc3
    unfold Audit.A4535.pvar at hv
    rw [he] at hv
    have h2d (i : Fin n) : IdentDistrib (fun ω => (Z i ω - μ) ^ 2)
        (fun ω => (X ω - μ) ^ 2) P P :=
      (hl i).comp (u := fun x => (x - μ) ^ 2) ((measurable_id.sub measurable_const).pow_const 2)
    have h3d (i : Fin n) : IdentDistrib (fun ω => |Z i ω - μ| ^ 3)
        (fun ω => |X ω - μ| ^ 3) P P :=
      (hl i).comp (u := fun x => |x - μ| ^ 3) (
        (show Continuous (fun x : ℝ => |x - μ| ^ 3) from
          ((continuous_id.sub continuous_const).abs.pow 3)).measurable)
    have bound := h Ω P n hn Z μ σ hσ hz (hi.congr ha) hd'
      (fun i => ⟨(hl i).symm.integrable_snd hx, (hl i).integral_eq.trans he⟩)
      (fun i => ⟨(h2d i).symm.integrable_snd hc2, (h2d i).integral_eq.trans hv⟩)
      (fun i => (h3d i).symm.integrable_snd h3) j s
    have hab : ∀ᵐ ω ∂P, ∀ i, Y i ω = Z i ω := ae_all_iff.mpr ha
    have hprob : P.real {ω | Real.sqrt n * (((∑ i, Y i ω) / (n : ℝ)) - μ) / σ ≤ s} =
        P.real {ω | Real.sqrt n * (((∑ i, Z i ω) / (n : ℝ)) - μ) / σ ≤ s} := by
      apply measureReal_congr
      filter_upwards [hab] with ω hω
      simp only [hω]
    rw [hprob, ← (h3d j).integral_eq]
    exact bound

/-- Reproduce the joint law on a space in any chosen universe. -/
theorem berryTransport.{u,v} (h : Audit.A4535.claim_4.{u}) :
    Audit.A4535.claim_4.{v} := by
  intro n Ω m P hp Y X μ σ hn hσ hi hd he hv h3 s
  let j : Fin n := ⟨0, hn⟩
  let T : Ω → ULift.{u} (Fin n → ℝ) := fun ω => ULift.up (fun i => Y i ω)
  let Z : Fin n → ULift.{u} (Fin n → ℝ) → ℝ := fun i z => z.down i
  let Q := P.map T
  have hm : ∀ i, AEMeasurable (Y i) P := fun i => (hd i).aemeasurable_fst
  have hmY : AEMeasurable (fun ω i => Y i ω) P := .of_eval hm
  have ht : AEMeasurable T P := measurable_up.comp_aemeasurable hmY
  have hz (i : Fin n) : Measurable (Z i) :=
    (measurable_pi_apply i).comp measurable_down
  have hmap (i : Fin n) : Q.map (Z i) = P.map (Y i) :=
    (hz i).aemeasurable.map_map_of_aemeasurable ht
  have hl (i : Fin n) : IdentDistrib (Z i) X Q P :=
    ⟨(hz i).aemeasurable, (hd i).aemeasurable_snd, (hmap i).trans (hd i).map_eq⟩
  have hind : iIndepFun Z Q := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hz i).aemeasurable)).mpr
    have hc : Q.map (fun z i => Z i z) = P.map (fun ω i => Y i ω) :=
      measurable_down.aemeasurable.map_map_of_aemeasurable ht
    simp only [hc, hmap]
    exact hi.map_fun_eq_pi_map hm
  have he' : Audit.A4535.expVal Q (Z j) = μ := (hl j).integral_eq.trans he
  have hv' : Audit.A4535.pvar Q (Z j) = σ ^ 2 := by
    unfold Audit.A4535.pvar at hv ⊢
    rw [he] at hv
    rw [he']
    exact ((hl j).comp (u := fun x => (x - μ) ^ 2)
      ((measurable_id.sub measurable_const).pow_const 2)).integral_eq.trans hv
  have hd3 : IdentDistrib (fun z => |Z j z - μ| ^ 3)
      (fun ω => |X ω - μ| ^ 3) Q P :=
    (hl j).comp (u := fun x => |x - μ| ^ 3)
      (show Continuous (fun x : ℝ => |x - μ| ^ 3) from
        ((continuous_id.sub continuous_const).abs.pow 3)).measurable
  have bound := h n (ULift.{u} (Fin n → ℝ)) Q Z (Z j) μ σ hn hσ hind
    (fun i => (hl i).trans (hl j).symm) he' hv' (hd3.symm.integrable_snd h3) s
  have hs : MeasurableSet {z | Real.sqrt n * (((∑ i, Z i z) / (n : ℝ)) - μ) / σ ≤ s} := by
    have hsum : Measurable (fun z => ∑ i, Z i z) :=
      Finset.measurable_sum _ (fun i _ => hz i)
    exact measurableSet_le ((measurable_const.mul
      ((hsum.div_const (n : ℝ)).sub measurable_const)).div_const σ) measurable_const
  unfold Q at bound
  rw [map_measureReal_apply_of_aemeasurable ht hs, hd3.integral_eq] at bound
  exact bound

theorem solution : Audit.A4535.claim_4 ↔ Audit.A4535s4.claim_1 :=
  ⟨fun h => berryBase.mp (berryTransport h),
   fun h => berryTransport (berryBase.mpr h)⟩

end Sub.S4622
