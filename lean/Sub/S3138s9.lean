import Mathlib
import Audit.A3138
import Audit.A3138s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3138s9

open Audit.A3138 MeasureTheory
open scoped ENNReal NNReal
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

private theorem sameRad (h : inradius Ω ≠ ⊤) :
    Audit.A3138s9.inradius d Ω = (inradius Ω).toReal := by
  let S := {r : ℝ | 0 ≤ r ∧ ∃ x, Metric.ball x r ⊆ Ω}
  have hle : ∀ r ∈ S, r ≤ (inradius Ω).toReal := by
    rintro r ⟨hr,x,hx⟩
    apply (ENNReal.ofReal_le_iff_le_toReal h).mp
    let t : ℝ≥0 := ⟨r,hr⟩
    rw [show ENNReal.ofReal r = ↑t from ENNReal.ofReal_coe_nnreal (p := t)]
    exact le_iSup₂_of_le t ⟨x,hx⟩ le_rfl
  change sSup S = _
  apply le_antisymm (Real.sSup_le hle ENNReal.toReal_nonneg)
  have sn : 0 ≤ sSup S := Real.sSup_nonneg fun _ h => h.1
  apply (ENNReal.le_ofReal_iff_toReal_le h sn).mp
  refine iSup_le fun r => iSup_le ?_
  rintro ⟨x,hx⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  exact le_csSup ⟨_,hle⟩ (show (r : ℝ) ∈ S from ⟨r.coe_nonneg,x,hx⟩)
private theorem residueMean (m : ℕ) [NeZero m] (f : (Fin d → ℤ) → ℝ) :
    (∑ y : Fin d → ZMod m, f (fun i => ((y i).val : ℤ))) / ((m : ℝ)^d) =
      Audit.A3138s9.avgMod d m f := by
  let e : Fin m ≃ ZMod m :=
    { toFun := fun a => (a.val : ZMod m)
      invFun := fun x => ⟨x.val,x.val_lt⟩
      left_inv := fun a => Fin.ext (ZMod.val_natCast_of_lt a.isLt)
      right_inv := fun x => ZMod.natCast_zmod_val x }
  let p := Equiv.piCongrRight (fun _ : Fin d => e)
  unfold Audit.A3138s9.avgMod
  rw [← p.sum_comp (fun y => f (fun i => ((y i).val : ℤ)))]
  have hv (y : Fin d → Fin m) (i : Fin d) : ((p y) i).val = (y i).val :=
    ZMod.val_natCast_of_lt (y i).isLt
  simp only [hv]

open scoped Classical in
private theorem meanΩ (f : (Fin d → ℤ) → ℝ) :
    (∑ᶠ z : Fin d → ℤ, if intPoint z ∈ Ω then f z else 0) / ((latPts Ω).ncard : ℝ) =
      Audit.A3138s9.avgOnLattice d Ω f := by
  classical
  have he : latPts Ω = Audit.A3138s9.latticePoints d Ω := rfl
  unfold Audit.A3138s9.avgOnLattice
  rw [← he]
  congr 1
  apply congrArg finsum
  funext x
  by_cases hx : intPoint x ∈ Ω
  · have h : x ∈ latPts Ω := hx
    simp [hx,h]
  · have h : x ∉ latPts Ω := hx
    simp [hx,h]
private theorem emptyRad (d : ℕ) : inradius (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  apply le_antisymm _ zero_le
  refine iSup_le fun r => iSup_le ?_
  rintro ⟨x,hx⟩
  rcases r.coe_nonneg.eq_or_lt with hr|hr
  · have hz : r = 0 := NNReal.eq hr.symm
    simp [hz]
  exact False.elim (hx (Metric.mem_ball_self hr))

private theorem zeroCase (Ω : Set (EuclideanSpace ℝ (Fin 0))) :
    Audit.A3138s9.inradius 0 Ω ≤ 0 := by
  rcases Ω.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · have h := sameRad (show inradius (∅ : Set (EuclideanSpace ℝ (Fin 0))) ≠ ⊤ by
      simp [emptyRad])
    rw [h,emptyRad]
    simp
  have h : Ω = Set.univ := Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
  rw [h,Audit.A3138s9.inradius]
  apply le_of_eq
  apply Real.sSup_of_not_bddAbove
  rintro ⟨R,hR⟩
  have hu : |R|+1 ≤ R := hR (show 0 ≤ |R|+1 ∧ ∃ z : EuclideanSpace ℝ (Fin 0),
      Metric.ball z (|R|+1) ⊆ Set.univ from ⟨by positivity,0,Set.subset_univ _⟩)
  linarith [le_abs_self R]
private theorem gainNonneg (m : ℕ) (f : (Fin d → ℤ) → ℝ) (hn : ∀ x, 0 ≤ f x) :
    0 ≤ Audit.A3138s9.avgMod d m f := by
  exact div_nonneg (Finset.sum_nonneg fun x _ => hn _) (by positivity)

theorem solution : Audit.A3138.claim_9 ↔ Audit.A3138s9.claim_1 := by
  classical
  constructor
  · intro h d
    obtain ⟨C,hC,K,hK,h⟩ := h d
    refine ⟨C,hC,K+1,by linarith,?_⟩
    intro m hm f hn hp Ω ho hb hc hr
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hp' := mul_pos hC hm'
    rcases d with _|d
    · exact False.elim ((zeroCase Ω).not_gt (hp'.trans_le hr))
    have hi := finiteRad (show IsConvexBody Ω from ⟨ho,hb,hc⟩)
    have hrad : ENNReal.ofReal (C * (m:ℝ)) ≤ inradius Ω :=
      (ENNReal.ofReal_le_iff_le_toReal hi).mpr ((sameRad hi) ▸ hr)
    letI : NeZero m := ⟨by omega⟩
    have hg := h m hm f hn hp Ω ⟨ho,hb,hc⟩ hrad
    rw [meanΩ, residueMean, ENNReal.toReal_div, ENNReal.toReal_ofReal hm'.le, ← sameRad hi] at hg
    exact hg.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : K ≤ K+1) (div_nonneg hm'.le (hp'.le.trans hr)))
      (gainNonneg m f hn))
  · intro h d
    obtain ⟨C,hC,K,hK,h⟩ := h d
    refine ⟨C,hC,K,hK.le,?_⟩
    intro m hm f hn hp Ω hb hr
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    letI : NeZero m := ⟨by omega⟩
    rcases d with _|d
    · have hu : Ω = Set.univ := by
        rcases Ω.eq_empty_or_nonempty with rfl|⟨x,hx⟩
        · rw [emptyRad] at hr
          exact False.elim ((ENNReal.ofReal_pos.mpr (mul_pos hC hm')).not_ge hr)
        exact Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
      rw [hu]
      have hv (x : Fin 0 → ℤ) : f x = f default := congrArg f (Subsingleton.elim _ _)
      simp only [latPts,Set.mem_univ, if_true, finsum_unique,
        Finset.sum_const, Fintype.sum_unique, Set.setOf_true, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_unique, hv, sub_self, abs_zero]
      simp [hv]
      exact mul_nonneg (mul_nonneg hK.le (by positivity)) (hn _)
    have hi := finiteRad hb
    rw [meanΩ,residueMean,ENNReal.toReal_div, ENNReal.toReal_ofReal hm'.le, ← sameRad hi]
    apply h m hm f hn hp Ω hb.1 hb.2.1 hb.2.2
    rw [sameRad hi]
    exact (ENNReal.ofReal_le_iff_le_toReal hi).mp hr

end Sub.S3138s9
