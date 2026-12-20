import Mathlib
import Audit.A3039
import Audit.A3039s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3039s4

open MeasureTheory Filter
open scoped ENNReal

set_option maxHeartbeats 100000 in
theorem dense_bridge {Ω P : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ev : P → Ω → ℝ)
    (hmeas : ∀ p, AEStronglyMeasurable (ev p) μ) :
    Dense {g : Lp ℝ 2 μ | ∃ p, g =ᵐ[μ] ev p} ↔
      ∀ (f : Ω → ℝ), MemLp f 2 μ → ∀ ε : ℝ, 0<ε →
        ∃ p, eLpNorm (fun x => f x - ev p x) 2 μ < ENNReal.ofReal ε := by
  classical
  rw [Metric.dense_iff]
  constructor
  · intro hd f hf ε hε
    obtain ⟨g,hg,⟨p,hp⟩⟩ := hd (hf.toLp f) ε hε
    refine ⟨p,?_⟩
    have hdist : dist (hf.toLp f) g < ε := by rw [dist_comm]; exact hg
    have he := (edist_lt_ofReal).mpr hdist
    rw [Lp.edist_def] at he
    have hnorm : eLpNorm (fun x => f x - ev p x) 2 μ =
        eLpNorm (⇑(hf.toLp f) - ⇑g) 2 μ :=
      eLpNorm_congr_ae (hf.coeFn_toLp.symm.sub hp.symm)
    rw [hnorm]
    exact he
  · intro hd f ε hε
    obtain ⟨p,hp⟩ := hd f (Lp.memLp f) ε hε
    have hsub : MemLp (fun x => f x - ev p x) 2 μ :=
      hp.trans ENNReal.ofReal_lt_top
    have hpoly : MemLp (ev p) 2 μ := by
      have he := (Lp.memLp f).sub hsub
      apply he.ae_eq
      filter_upwards with x
      change f x - (f x - ev p x) = ev p x
      ring
    let g := hpoly.toLp (ev p)
    refine ⟨g,?_,⟨p,hpoly.coeFn_toLp⟩⟩
    change dist g f < ε
    rw [dist_comm,← edist_lt_ofReal,Lp.edist_def]
    have he : eLpNorm (⇑f - ⇑g) 2 μ = eLpNorm (fun x => f x-ev p x) 2 μ :=
      eLpNorm_congr_ae (ae_eq_rfl.sub hpoly.coeFn_toLp)
    rwa [he]

set_option maxHeartbeats 100000 in
theorem single_bridge (n : ℕ) (μ : Measure (Fin n → ℝ)) :
    Audit.A3039.PolyDenseL2 μ ↔ Audit.A3039s4.DensePoly n μ := by
  unfold Audit.A3039.PolyDenseL2 Audit.A3039s4.DensePoly
  exact dense_bridge μ (fun p x => MvPolynomial.eval x p)
    (fun p => (MvPolynomial.continuous_eval p).aestronglyMeasurable)

set_option maxHeartbeats 100000 in
theorem product_bridge (m n : ℕ) (μ : Measure ((Fin m → ℝ) × (Fin n → ℝ))) :
    Dense {f : Lp ℝ 2 μ | ∃ p : MvPolynomial (Fin m ⊕ Fin n) ℝ,
      ∀ᵐ z ∂μ, f z = MvPolynomial.eval (Sum.elim z.1 z.2) p} ↔
    Audit.A3039s4.DensePolyProd m n μ := by
  unfold Audit.A3039s4.DensePolyProd
  apply dense_bridge μ (fun p z => MvPolynomial.eval (Sum.elim z.1 z.2) p)
  intro p
  have hc : Continuous (fun z : (Fin m → ℝ) × (Fin n → ℝ) => Sum.elim z.1 z.2) := by
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp continuous_fst
    | inr i => exact (continuous_apply i).comp continuous_snd
  exact ((MvPolynomial.continuous_eval p).comp hc).aestronglyMeasurable

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3039.claim_4 ↔ Audit.A3039s4.claim_1 := by
  unfold Audit.A3039.claim_4 Audit.A3039s4.claim_1 Audit.A3039.HasFiniteMoments Audit.A3039s4.FiniteMoments Audit.A3039.PolyDenseL2Prod
  simp only [single_bridge,product_bridge]

end Sub.S3039s4
