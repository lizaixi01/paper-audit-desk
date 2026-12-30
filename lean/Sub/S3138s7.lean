import Mathlib
import Audit.A3138
import Audit.A3138s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3138s7

open Audit.A3138 Audit.A3138s7 MeasureTheory
open scoped ENNReal NNReal
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

private theorem bodyIff : IsConvexBody Ω ↔ ConvexBodyAux Ω := by
  unfold IsConvexBody ConvexBodyAux
  rw [Metric.isBounded_iff_subset_closedBall 0]

private theorem finiteRad [Nontrivial (EuclideanSpace ℝ (Fin d))]
    (h : IsConvexBody Ω) : inradius Ω ≠ ⊤ := by
  have hb : inradius Ω ≤ ENNReal.ofReal (Metric.diam Ω) := by
    refine iSup_le fun r => iSup_le ?_
    rintro ⟨x,hx⟩
    have m := Metric.diam_mono hx h.2.1
    rw [Metric.diam_ball_eq x r.coe_nonneg] at m
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith [r.coe_nonneg])
  exact ne_of_lt (hb.trans_lt ENNReal.ofReal_lt_top)

private theorem sameRad (h : inradius Ω ≠ ⊤) :
    inradiusAux Ω = (inradius Ω).toReal := by
  let S := {r : ℝ | ∃ x, 0 < r ∧ Metric.ball x r ⊆ Ω}
  have hle : ∀ r ∈ S, r ≤ (inradius Ω).toReal := by
    rintro r ⟨x,hr,hx⟩
    apply (ENNReal.ofReal_le_iff_le_toReal h).mp
    let t : ℝ≥0 := ⟨r,hr.le⟩
    rw [show ENNReal.ofReal r = ↑t from ENNReal.ofReal_coe_nnreal (p := t)]
    exact le_iSup₂_of_le t ⟨x,hx⟩ le_rfl
  change sSup S = _
  apply le_antisymm (Real.sSup_le hle ENNReal.toReal_nonneg)
  have sn : 0 ≤ sSup S := Real.sSup_nonneg fun _ ⟨_,r,_⟩ => r.le
  apply (ENNReal.le_ofReal_iff_toReal_le h sn).mp
  refine iSup_le fun r => iSup_le ?_
  rintro ⟨x,hx⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  rcases r.coe_nonneg.eq_or_lt with hr|hr
  · exact hr ▸ sn
  exact le_csSup ⟨_,hle⟩ (show (r : ℝ) ∈ S from ⟨x,hr,hx⟩)
private theorem boundsIff (h : IsConvexBody Ω) (hrd : inradius Ω ≠ ⊤)
    {r C : ℝ} (hr : 0 < r) (hc : 0 ≤ C) (hlt : ENNReal.ofReal r < inradius Ω) :
    (volume (Metric.thickening r (frontier Ω)) ≤
        ENNReal.ofReal C * (ENNReal.ofReal r / inradius Ω) * volume Ω) ↔
    (volume (Metric.thickening r (frontier Ω))).toReal ≤
        C * (r / inradiusAux Ω) * (volume Ω).toReal := by
  have h0 := (lt_trans (ENNReal.ofReal_pos.mpr hr) hlt).ne'
  have bd : Bornology.IsBounded (frontier Ω) := h.2.1.closure.subset frontier_subset_closure
  have hf : volume (Metric.thickening r (frontier Ω)) ≠ ⊤ := bd.thickening.measure_lt_top.ne
  have hf' : ENNReal.ofReal C * (ENNReal.ofReal r / inradius Ω) * volume Ω ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.div_ne_top ENNReal.ofReal_ne_top h0)) h.2.1.measure_lt_top.ne
  rw [← ENNReal.toReal_le_toReal hf hf', sameRad hrd, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_div, ENNReal.toReal_ofReal hr.le]

private theorem trivialFrontier [Subsingleton (EuclideanSpace ℝ (Fin d))] :
    frontier Ω = ∅ := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  have hu : Ω = Set.univ := Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
  simp [hu]
theorem solution : Audit.A3138.claim_7 ↔ Audit.A3138s7.claim_1 := by
  constructor
  · intro h d
    obtain ⟨C,hC,h⟩ := h d
    refine ⟨C+1,by linarith,?_⟩
    intro Ω hb r hr hlt
    have hn : 0 ≤ (C+1) * (r / inradiusAux Ω) * (volume Ω).toReal := by
      have hi := hr.trans hlt
      positivity
    rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin d)) with hi|hi
    · simpa [trivialFrontier] using hn
    have hΩ := bodyIff.mpr hb
    have hf := finiteRad hΩ
    have hi' : ENNReal.ofReal r < inradius Ω :=
      (ENNReal.ofReal_lt_iff_lt_toReal hr.le hf).mpr ((sameRad hf) ▸ hlt)
    refine ((boundsIff hΩ hf hr hC hi').mp (h Ω hΩ r hr hi')).trans ?_
    have hpos := hr.trans hlt
    gcongr
    linarith
  · intro h d
    obtain ⟨C,hC,h⟩ := h d
    refine ⟨C,hC.le,?_⟩
    intro Ω hΩ r hr hlt
    rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin d)) with hi|hi
    · simp [trivialFrontier]
    have hf := finiteRad hΩ
    apply (boundsIff hΩ hf hr hC.le hlt).mpr
    apply h Ω (bodyIff.mp hΩ) r hr
    rw [sameRad hf]
    exact (ENNReal.ofReal_lt_iff_lt_toReal hr.le hf).mp hlt

end Sub.S3138s7
