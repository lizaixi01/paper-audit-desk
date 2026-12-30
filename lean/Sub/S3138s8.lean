import Mathlib
import Audit.A3138
import Audit.A3138s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3138s8

open Audit.A3138 Metric
open scoped NNReal ENNReal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def rad (s : Set E) : ℝ :=
  sSup {r : ℝ | ∃ x : E, Metric.ball x r ⊆ s}

private theorem radZero (s : Set E) : ∃ x : E, Metric.ball x 0 ⊆ s :=
  ⟨0,by simp⟩

private theorem radNonneg (s : Set E) : 0 ≤ rad s := by
  unfold rad
  by_cases h : BddAbove {r : ℝ | ∃ x : E, Metric.ball x r ⊆ s}
  · exact le_csSup h (radZero s)
  rw [Real.sSup_of_not_bddAbove h]

private theorem ballLe [Nontrivial E] {s : Set E} (hb : Bornology.IsBounded s)
    {r : ℝ} {x : E} (hr : Metric.ball x r ⊆ s) : r ≤ rad s := by
  apply le_csSup _ (show r ∈ {t : ℝ | ∃ c, Metric.ball c t ⊆ s} from ⟨x,hr⟩)
  refine ⟨Metric.diam s,?_⟩
  rintro t ⟨c,hc⟩
  by_cases ht : 0 ≤ t
  · have u := Metric.diam_mono hc hb
    rw [Metric.diam_ball_eq c ht] at u
    linarith
  exact (le_of_not_ge ht).trans Metric.diam_nonneg

private noncomputable def gain (e : E ≃L[ℝ] F) : ℝ := (‖e.toContinuousLinearMap‖₊ : ℝ) + 1

private theorem oneGain (e : E ≃L[ℝ] F) : 1 ≤ gain e := by
  unfold gain
  exact le_add_of_nonneg_left (by positivity)

private theorem radiusPush [Nontrivial E] (e : E ≃L[ℝ] F) (s : Set E)
    (hb : Bornology.IsBounded s) : rad (e '' s) ≤ gain e * rad s := by
  have hk := lt_of_lt_of_le zero_lt_one (oneGain e)
  refine Real.sSup_le ?_ (mul_nonneg hk.le (radNonneg s))
  rintro r ⟨y,hy⟩
  rw [mul_comm, ← div_le_iff₀ hk]
  apply ballLe hb (x := e.symm y)
  intro x hx
  have he : e x ∈ e '' s := by
    apply hy
    have hh := e.toContinuousLinearMap.lipschitz.dist_le_mul x (e.symm y)
    change dist (e x) (e (e.symm y)) ≤ (‖e.toContinuousLinearMap‖₊ : ℝ) * dist x (e.symm y) at hh
    rw [e.apply_symm_apply] at hh
    apply lt_of_le_of_lt hh
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show (‖e.toContinuousLinearMap‖₊ : ℝ) ≤ gain e from le_add_of_nonneg_right zero_le_one) dist_nonneg)
    rw [mul_comm]
    exact (lt_div_iff₀ hk).mp hx
  exact e.injective.mem_set_image.mp he
private theorem restore (e : E ≃L[ℝ] F) (s : Set F) : e '' (e.symm '' s) = s := by
  simp [Set.image_image]

private theorem ratioL {K g m r s : ℝ} (hk : 0 ≤ K) (hm : 0 ≤ m)
    (hr : 0 < r) (hs : 0 < s) (bound : r ≤ g * s) :
    K * (m / s) ≤ (K*g) * (m / r) := by
  rw [mul_div_assoc', mul_div_assoc']
  apply (div_le_div_iff₀ hs hr).mpr
  convert mul_le_mul_of_nonneg_left bound (mul_nonneg hk hm) using 1
  ring

private theorem pushBody (e : E ≃L[ℝ] F) {s : Set E} (ho : IsOpen s)
    (hb : Bornology.IsBounded s) (hc : Convex ℝ s) :
    IsOpen (e '' s) ∧ Bornology.IsBounded (e '' s) ∧ Convex ℝ (e '' s) :=
  ⟨e.isOpenMap s ho,e.toContinuousLinearMap.lipschitz.isBounded_image hb,
    hc.linear_image e.toLinearEquiv.toLinearMap⟩
variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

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


private theorem euclideanRad [Nontrivial (EuclideanSpace ℝ (Fin d))] (hb : IsConvexBody Ω) :
    rad Ω = (inradius Ω).toReal := by
  have hi := finiteRad hb
  apply le_antisymm
  · refine Real.sSup_le ?_ ENNReal.toReal_nonneg
    rintro r ⟨x,hx⟩
    by_cases hr : 0 ≤ r
    · apply (ENNReal.ofReal_le_iff_le_toReal hi).mp
      let t : ℝ≥0 := ⟨r,hr⟩
      rw [show ENNReal.ofReal r = ↑t from ENNReal.ofReal_coe_nnreal (p := t)]
      exact le_iSup₂_of_le t ⟨x,hx⟩ le_rfl
    exact (le_of_not_ge hr).trans ENNReal.toReal_nonneg
  apply (ENNReal.le_ofReal_iff_toReal_le hi (radNonneg _)).mp
  refine iSup_le fun r => iSup_le ?_
  rintro ⟨x,hx⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (ballLe hb.2.1 hx)

private theorem latticeNonempty (T : Set (Fin d → ℝ)) (hr : 1 < rad T) :
    (Audit.A3138s8.latticeSet T).Nonempty := by
  let S := {r : ℝ | ∃ x, Metric.ball x r ⊆ T}
  obtain ⟨r,⟨x,hx⟩,h⟩ := exists_lt_of_lt_csSup (show S.Nonempty from ⟨0,radZero _⟩) hr
  refine ⟨fun i => ⌊x i⌋,hx ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff (by linarith : 0 < r)]
  intro i
  change dist (↑⌊x i⌋ : ℝ) (x i) < r
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (x i)]

private noncomputable def coords (d : ℕ) := EuclideanSpace.equiv (Fin d) ℝ

private theorem memImage (z : Fin d → ℤ) :
    Audit.A3138s8.embZ z ∈ coords d '' Ω ↔ intPoint z ∈ Ω :=
  Set.mem_image_equiv (f := (coords d).toEquiv)

private theorem latImage :
    Audit.A3138s8.latticeSet (coords d '' Ω) = latPts Ω := by
  ext z
  exact memImage z

private theorem resImage (m : ℕ) (a : Fin d → ZMod m) :
    Audit.A3138s8.residueSet (coords d '' Ω) m a =
       {z : Fin d → ℤ | intPoint z ∈ Ω ∧ ∀ i, (z i : ZMod m) = a i} := by
  ext z
  exact and_congr_left' (memImage z)
private theorem emptyRad (d : ℕ) : inradius (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  apply le_antisymm _ zero_le
  refine iSup_le fun r => iSup_le ?_
  rintro ⟨x,hx⟩
  rcases r.coe_nonneg.eq_or_lt with hr|hr
  · have hz : r = 0 := NNReal.eq hr.symm
    simp [hz]
  exact False.elim (hx (Metric.mem_ball_self hr))

private theorem unboundedRad : rad (Set.univ : Set (Fin 0 → ℝ)) = 0 := by
  apply Real.sSup_of_not_bddAbove
  rintro ⟨R,hR⟩
  have hu : R+1 ≤ R := hR (show ∃ x : Fin 0 → ℝ, Metric.ball x (R+1) ⊆ Set.univ
    from ⟨0,Set.subset_univ _⟩)
  linarith

theorem solution : Audit.A3138.claim_8 ↔ Audit.A3138s8.claim_1 := by
  constructor
  · intro h d
    obtain ⟨C,hC,K,hK,h⟩ := h d
    let G := gain (coords d)
    have hg : 0 < G := zero_lt_one.trans_le (oneGain _)
    refine ⟨max 1 (G*C),le_max_left _ _, K*G,mul_nonneg hK hg.le,?_⟩
    intro m hm a S ho hb hc hn hr
    have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hm₀ : (0:ℝ) < m := by linarith
    change max 1 (G*C) * (m : ℝ) ≤ rad S at hr
    have bound : G*(C*(m : ℝ)) ≤ rad S := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hm₀.le).trans hr
    have hs := lt_of_lt_of_le (mul_pos hg (mul_pos hC hm₀)) bound
    rcases d with _|d
    · obtain ⟨z,hz⟩ := hn
      have hu : S = Set.univ := Set.eq_univ_of_forall fun x =>
        Subsingleton.elim (Audit.A3138s8.embZ z) x ▸ (show Audit.A3138s8.embZ z ∈ S from hz)
      rw [hu,unboundedRad] at hs
      exact False.elim (lt_irrefl _ hs)
    obtain ⟨R,_,hR⟩ := hb
    have hb' : Bornology.IsBounded S := Metric.isBounded_iff.mpr ⟨R,hR⟩
    let T := (coords (d+1)).symm '' S
    have hT : IsConvexBody T := pushBody (coords (d+1)).symm ho hb' hc
    have inv : coords (d+1) '' T = S := restore _ _
    have bnd : rad S ≤ G * rad T := by
      have r := radiusPush (coords (d+1)) T hT.2.1
      rwa [inv] at r
    have ht : C*(m:ℝ) ≤ rad T := le_of_mul_le_mul_left (bound.trans bnd) hg
    have he : ENNReal.ofReal (C*(m:ℝ)) ≤ inradius T := by
      rw [ENNReal.ofReal_le_iff_le_toReal (finiteRad hT),← euclideanRad hT]
      exact ht
    have aux := h m hm a T hT he
    rw [ENNReal.toReal_div,ENNReal.toReal_ofReal hm₀.le,← euclideanRad hT] at aux
    rw [← inv,resImage,latImage,inv]
    exact aux.trans (mul_le_mul_of_nonneg_right
      (ratioL hK hm₀.le hs ((mul_pos hC hm₀).trans_le ht) bnd) (by positivity))
  · intro h d
    obtain ⟨C,hC,K,hK,h⟩ := h d
    let G := gain (coords d).symm
    have hg : 0 < G := zero_lt_one.trans_le (oneGain _)
    refine ⟨G*(C+1), by positivity,K*G,mul_nonneg hK hg.le,?_⟩
    intro m hm a S hb hr
    have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hm₀ : (0:ℝ) < m := by linarith
    rcases d with _|d
    · have hu : S = Set.univ := by
        rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
        · rw [emptyRad] at hr
          exact False.elim ((ENNReal.ofReal_pos.mpr (by positivity)).not_ge hr)
        exact Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
      have he : {z : Fin 0 → ℤ | intPoint z ∈ S ∧ ∀ i, (z i : ZMod m) = a i} = Set.univ := by
        exact Set.eq_univ_of_forall fun z => ⟨by rw [hu];trivial,fun i => Fin.elim0 i⟩
      rw [he,hu]
      simp [latPts,Set.ncard_univ,Nat.card_eq_fintype_card]
      positivity
    rw [ENNReal.ofReal_le_iff_le_toReal (finiteRad hb),← euclideanRad hb,mul_assoc] at hr
    have hs : 0 < rad S := lt_of_lt_of_le (by positivity) hr
    let T := coords (d+1) '' S
    obtain ⟨ho,hb',hc⟩ := pushBody (coords (d+1)) hb.1 hb.2.1 hb.2.2
    have bnd : rad S ≤ G * rad T := by
      have r := radiusPush (coords (d+1)).symm T hb'
      have inv : (coords (d+1)).symm '' T = S := restore _ _
      rwa [inv] at r
    have ht : (C+1)*(m:ℝ) ≤ rad T := le_of_mul_le_mul_left (hr.trans bnd) hg
    have ht₁ : 1 < rad T := by nlinarith
    have hbd : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ R :=
      ⟨Metric.diam T,Metric.diam_nonneg,fun _ hx _ hy => Metric.dist_le_diam_of_mem hb' hx hy⟩
    have hsmall : C*(m:ℝ) ≤ rad T := by nlinarith
    have aux := h m hm a T ho hbd hc (latticeNonempty T ht₁) hsmall
    unfold T at aux
    rw [latImage,resImage] at aux
    rw [ENNReal.toReal_div,ENNReal.toReal_ofReal hm₀.le,← euclideanRad hb]
    exact aux.trans (mul_le_mul_of_nonneg_right
      (ratioL hK hm₀.le hs (zero_lt_one.trans ht₁) bnd) (by positivity))

end Sub.S3138s8
