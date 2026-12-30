import Mathlib
import Audit.A2660
import Audit.A2660s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2660s4

open Audit.A2660
open Audit.A2660s4 (samuelsConjectureAt fzero pval qval)
open Finset Filter Topology MeasureTheory ProbabilityTheory
private theorem law_inf (l : ℕ) (x : ℝ) (hx : 0 < x) :
    samuelsInf l (fun _ => x) = pval l x := by
  unfold samuelsInf pval
  congr 1
  ext p
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨Ω,m,P,hP,X,hm,_,hn,hi,he,rfl⟩
    let T : Ω → Fin l → ℝ := fun w i => X i w
    have ht : Measurable T := measurable_pi_lambda hm
    haveI hp : IsProbabilityMeasure (P.map T) := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr hP
    refine ⟨P.map T,hp,?_,?_,?_,?_⟩
    · refine (iIndepFun_iff_map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)).mpr ?_
      change (P.map T).map id = _
      rw [Measure.map_id]
      simp only [Measure.map_map (measurable_pi_apply _) ht]
      exact hi.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)
    · intro i
      rw [integral_map ht.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
      exact he i
    · intro i
      apply (ae_map_iff ht.aemeasurable (measurableSet_le measurable_const (measurable_pi_apply i))).mpr
      exact Eventually.of_forall (hn i)
    · rw [Measure.map_apply ht (measurableSet_lt (by fun_prop) measurable_const)]
      rfl
  · rintro ⟨P,hP,hi,he,hn,rfl⟩
    let Y (i : Fin l) (y : Fin l → ℝ) := max (y i) 0
    have ha (i : Fin l) : (fun y : Fin l → ℝ => y i) =ᵐ[P] Y i := by
      filter_upwards [hn i] with y hy using (max_eq_left hy).symm
    refine ⟨Fin l → ℝ,inferInstance,P,hP,Y,fun i => (measurable_pi_apply i).max measurable_const,
      ?_,fun i y => le_max_right _ _,hi.congr ha,?_,?_⟩
    · intro i
      apply (integrable_congr (ha i)).mp
      by_contra h
      exact hx.ne ((integral_undef h).symm.trans (he i))
    · intro i
      exact (integral_congr_ae (ha i).symm).trans (he i)
    · congr 1
      apply measure_congr
      filter_upwards [ae_all_iff.mpr hn] with y hy
      simp only [Set.mem_setOf_eq, Y, max_eq_left (hy _)]
private theorem term_eq (l : ℕ) (x : ℝ) (t : Fin l) :
    Q_val l (fun _ => x) t = qval l x t.val := by
  have h₁ : univ.filter (fun j : Fin l => j.val < t.val) = Iio t := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_Iio,Fin.lt_def]
  have h₂ : univ.filter (fun j : Fin l => t.val ≤ j.val) = Ici t := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_Ici,Fin.le_def]
  unfold Q_val qval
  rw [h₂,h₁,sum_const,Fin.card_Iio,nsmul_eq_mul,prod_const,Fin.card_Ici,
    prod_const,Nat.card_Icc,Nat.succ_sub_succ_eq_sub]
private theorem samuels (l : ℕ) (x : ℝ) (hx : 0 < x) (hne : (univ : Finset (Fin l)).Nonempty) :
    samuelsInf l (fun _ => x) = univ.inf' hne (Q_val l (fun _ => x)) ↔ samuelsConjectureAt l x := by
  rw [law_inf l x hx]
  constructor
  · intro h
    constructor
    · intro t ht
      rw [h,← term_eq l x ⟨t,ht⟩]
      exact inf'_le _ (mem_univ _)
    · obtain ⟨t,_,ht⟩ := exists_mem_eq_inf' hne (Q_val l (fun _ => x))
      exact ⟨t.val,t.isLt,h.trans (ht.trans (term_eq l x t))⟩
  · rintro ⟨hall,t,ht,he⟩
    apply le_antisymm
    · exact le_inf' _ _ fun i _ => (hall _ i.isLt).trans_eq (term_eq l x i).symm
    · rw [he,← term_eq l x ⟨t,ht⟩]
      exact inf'_le _ (mem_univ _)
private theorem zero_deg {m : ℕ} (H : Finset (Finset (Fin m))) :
    minDeg 0 H = H.card := by
  unfold minDeg
  have hh : {t : ℕ | ∃ S ∈ (univ : Finset (Fin m)).powersetCard 0, deg H S = t} =
      {H.card} := by
    ext t
    simp [deg,mem_powersetCard,card_eq_zero,eq_comm]
  rw [hh,csInf_singleton]
private theorem frac_eq {m : ℕ} (H : Finset (Finset (Fin m))) :
    nuStar H = Audit.A2660s4.nuStar m H := by
  unfold nuStar Audit.A2660s4.nuStar isFracMatching
  simp only [and_assoc]
private theorem threshold (l m : ℕ) (s : ℝ) (hs : 0 < s) :
    f_d l m 0 s = fzero l m s := by
  classical
  let bad := univ.filter (fun H : Finset (Finset (Fin m)) => (∀ e ∈ H, e.card = l) ∧ nuStar H < s)
  let T := {k : ℕ | ∀ H : Finset (Finset (Fin m)), isKGraph m l H → k ≤ minDeg 0 H → s ≤ nuStar H}
  have ht : bad.sup card + 1 ∈ T := by
    intro H hk hk'
    rw [zero_deg] at hk'
    by_contra! h
    have hmem : H ∈ bad := mem_filter.mpr ⟨mem_univ _,hk,h⟩
    exact Nat.not_succ_le_self _ (hk'.trans (le_sup (f:=card) hmem))
  have h0 : nuStar (∅ : Finset (Finset (Fin m))) = 0 := by
    unfold nuStar
    have h : {t : ℝ | ∃ w, isFracMatching (∅ : Finset (Finset (Fin m))) w ∧
        t = ∑ e ∈ (∅ : Finset (Finset (Fin m))), w e} = {0} := by
      ext t
      simp [isFracMatching]
    rw [h,csSup_singleton]
  have hb : bad.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [isKGraph],h0.trans_lt hs⟩⟩
  have key : sInf T = bad.sup card + 1 := by
    refine le_antisymm (Nat.sInf_le ht) ?_
    have hk : sInf T ∈ T := Nat.sInf_mem ⟨_,ht⟩
    have aux : ∀ H ∈ bad, card H < sInf T := by
      intro H hH
      obtain ⟨_,hK,hb'⟩ := mem_filter.mp hH
      by_contra! hp
      exact hb'.not_ge (hk H hK (by rwa [zero_deg]))
    obtain ⟨H,hH,h⟩ := Finset.exists_mem_eq_sup bad hb card
    rw [h]
    exact Nat.succ_le_of_lt (aux H hH)
  unfold fzero
  simp only [← frac_eq]
  exact key
private theorem asymp (l : ℕ) (hl : 3 ≤ l) (x : ℝ) (hx : 0 < x)
    (hb : x ≤ 1 / ((l : ℝ) + 1)) :
    Tendsto (fun m : ℕ => (f_d l m 0 (x * (m : ℝ)) : ℝ) /
        ((1 - (1 - x) ^ l) * (m.choose l : ℝ))) atTop (𝓝 1) ↔
    Asymptotics.IsEquivalent atTop (fun m : ℕ => (fzero l m (x * (m : ℝ)) : ℝ))
      (fun m : ℕ => (1 - (1 - x) ^ l) * (m.choose l : ℝ)) := by
  have hl' : 0 < l := by omega
  have hk : x < 1 := hb.trans_lt (by
    rw [div_lt_iff₀ (by positivity), one_mul]
    exact lt_add_of_pos_left _ (by positivity))
  have hp : 0 < 1 - (1 - x) ^ l :=
    sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hk.le) (by linarith) hl'.ne')
  have hn : ∀ᶠ m : ℕ in atTop, (1 - (1 - x) ^ l) * (m.choose l : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop l] with m hm
    have h := Nat.choose_pos hm
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hn]
  apply tendsto_congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [Pi.div_apply,threshold l m _ (mul_pos hx (by exact_mod_cast hm : 0 < (m : ℝ)))]
theorem solution : Audit.A2660.claim_4 ↔ Audit.A2660s4.claim_1 := by
  constructor
  · intro h l x hl hx hb hs
    apply (asymp l hl x hx hb).mp
    exact h l hl x hx hb ((samuels l x hx _).mpr hs)
  · intro h l hl x hx hb hs
    apply (asymp l hl x hx hb).mpr
    exact h l x hl hx hb ((samuels l x hx ⟨⟨0,by omega⟩,mem_univ _⟩).mp hs)

end Sub.S2660s4
