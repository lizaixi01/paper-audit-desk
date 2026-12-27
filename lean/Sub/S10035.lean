import Audit.A9827
import Audit.A9827s1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10035

open Audit.A9827 Audit.A9827s1 MeasureTheory Filter Set
open scoped Topology

theorem smoothness (f : ℝ → ℝ) : completelyR f ↔ cmPos f := by
  have eq (k : ℕ) : Set.EqOn (iteratedDerivWithin k f (Ioi 0)) (iteratedDeriv k f) (Ioi 0) :=
    iteratedDerivWithin_of_isOpen isOpen_Ioi
  constructor
  · intro h
    refine ⟨?_,fun k x hx => (h k x hx).2⟩
    intro k
    have hw (m : ℕ) : DifferentiableOn ℝ (iteratedDerivWithin m f (Ioi 0)) (Ioi 0) :=
      (show DifferentiableOn ℝ (iteratedDeriv m f) (Ioi 0) from
        fun x hx => (h m x hx).1.differentiableWithinAt).congr (eq m)
    simpa using contDiffOn_of_differentiableOn_deriv (n := (k : ℕ∞)) (fun m _ => hw m)
  · rintro ⟨h,hs⟩ k x hx
    have hw := (h (k+1)).differentiableOn_iteratedDerivWithin (m := k)
      (by exact_mod_cast Nat.lt_succ_self k) isOpen_Ioi.uniqueDiffOn
    exact ⟨(hw.congr (eq k).symm).differentiableAt (isOpen_Ioi.mem_nhds hx), hs k x hx⟩

theorem restrictLaplace (f : ℝ → ℝ) :
    (∃ σ : Measure ℝ, (∀ᵐ s ∂σ, 0 ≤ s) ∧ hasLaplaceR f σ) ↔
    ∃ μ : Measure ℝ, ∀ t : ℝ, 0 < t →
      IntegrableOn (fun s => Real.exp (-t*s)) (Ici 0) μ ∧
      f t = ∫ s in Ici 0, Real.exp (-t*s) ∂μ := by
  constructor
  · rintro ⟨σ,hs,hf⟩
    refine ⟨σ,fun t ht => ?_⟩
    unfold IntegrableOn
    rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ s ∂σ, s ∈ Ici 0 from hs)]
    exact hf t ht
  · rintro ⟨μ,hf⟩
    exact ⟨μ.restrict (Ici 0), ae_restrict_mem measurableSet_Ici,hf⟩

theorem noAtom {f : ℝ → ℝ} {μ : Measure ℝ} (hm : ∀ᵐ s ∂μ, 0 ≤ s)
    (hf : hasLaplaceR f μ) :
    Tendsto f atTop (𝓝 0) ↔ ∀ᵐ s ∂μ, 0 < s := by
  let G : ℝ → ℝ := fun s => if s = 0 then 1 else 0
  let F : ℝ → ℝ → ℝ := fun t s => Real.exp (-t*s)
  have hi : Integrable G μ := by
    have he : G = ({0} : Set ℝ).indicator (F 1) := by
      ext s
      by_cases h : s = 0 <;> simp [G,F,h]
    rw [he]
    exact (hf 1 one_pos).1.indicator (measurableSet_singleton _)
  have hl : Tendsto (fun t => ∫ s, F t s ∂μ) atTop (𝓝 (∫ s, G s ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F 1) ?_ ?_ (hf 1 one_pos).1 ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact (hf t ht).1.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      filter_upwards [hm] with s hs
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) hs)
    · filter_upwards [hm] with s hs
      rcases hs.eq_or_lt with hs|hs
      · subst s
        simp [G,F]
      · have ht : Tendsto (fun t : ℝ => -t*s) atTop atBot := by
          simp_rw [neg_mul]
          exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hs)
        simpa [G,F,ne_of_gt hs, Function.comp_def] using (Real.tendsto_exp_atBot.comp ht)
  have hl' : Tendsto f atTop (𝓝 (∫ s, G s ∂μ)) := by
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (hf t ht).2.symm
  constructor
  · intro h
    have ho := (integral_eq_zero_iff_of_nonneg_ae (f := G)
      (ae_of_all _ (fun s => by simp [G]; split <;> simp)) hi).mp (tendsto_nhds_unique hl' h)
    filter_upwards [hm,ho] with s hs hv
    exact lt_of_le_of_ne hs (by intro e; subst s; simp [G] at hv)
  · intro h
    have hz : G =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [h] with s hs
      simp [G,ne_of_gt hs]
    rwa [integral_congr_ae hz,integral_zero] at hl'

theorem solution : Audit.A9827.claim_1 ↔ Audit.A9827s1.claim_1 := by
  constructor
  · intro h f
    exact (smoothness f).symm.trans ((h f).1.trans (restrictLaplace f))
  · intro h f
    have eq := (smoothness f).trans ((h f).trans (restrictLaplace f).symm)
    refine ⟨eq,?_⟩
    constructor
    · rintro ⟨hc,hl⟩
      obtain ⟨μ,hm,hf⟩ := eq.mp hc
      exact ⟨μ,(noAtom hm hf).mp hl,hf⟩
    · rintro ⟨μ,hm,hf⟩
      have h0 : ∀ᵐ s ∂μ, 0 ≤ s := hm.mono (fun _ hpos => hpos.le)
      exact ⟨eq.mpr ⟨μ,h0,hf⟩,(noAtom h0 hf).mpr hm⟩

end Sub.S10035
