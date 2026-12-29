import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10684

open Real Finset

abbrev Slot57 (K : ℕ) := ℝ × (Fin K → ℝ)

def feasible57 {K : ℕ} (s : Slot57 K) : Prop :=
  0 ≤ s.1 ∧ (∀ i, 0 ≤ s.2 i) ∧ s.1 + ∑ i, s.2 i ≤ 1

-- [REPAIR] IMPLICIT_GUARD At u = 0 the throughput is zero as in the
-- continuous extension of (6). No positive-time constraint is added.
noncomputable def rate57 (g d u : ℝ) : ℝ :=
  u * Real.log (1 + g*d/u) / Real.log 2

noncomputable def total57 {K : ℕ} (g : Fin K → ℝ) (s : Slot57 K) : ℝ :=
  ∑ i, rate57 (g i) s.1 (s.2 i)

noncomputable def f57 (z : ℝ) : ℝ := z * Real.log z - z + 1

noncomputable def alloc57 {K : ℕ} (g : Fin K → ℝ) (z : ℝ) : Slot57 K :=
  ((z - 1) / ((∑ i, g i) + z - 1), fun i => g i / ((∑ j, g j) + z - 1))


noncomputable def attain57 {K : ℕ} (g : Fin K → ℝ) : Set (Fin K → ℝ) :=
  {r | ∃ s : Slot57 K, feasible57 s ∧ ∀ i, r i ≤ rate57 (g i) s.1 (s.2 i)}

noncomputable def lag57 {K : ℕ} (g l : Fin K → ℝ) (R : ℝ) (s : Slot57 K) : ℝ :=
  - ∑ i, l i * (rate57 (g i) s.1 (s.2 i) - R)


theorem tangent57 {g d u z : ℝ} (hg : 0 ≤ g) (hd : 0 ≤ d) (hu : 0 ≤ u) (hz : 0 < z) :
    z * Real.log 2 * rate57 g d u ≤ f57 z * u + g*d ∧
    (z * Real.log 2 * rate57 g d u = f57 z * u + g*d ↔ g*d = (z - 1)*u) := by
  rcases hu.eq_or_lt with hu0 | hu'
  · subst u
    simp only [rate57, zero_mul, zero_div, mul_zero, zero_add]
    exact ⟨mul_nonneg hg hd, eq_comm⟩
  let x := 1 + g*d/u
  have hx : 0 < x := by unfold x; positivity
  have hxu : x * u = u + g*d := by
    rw [show x = 1 + g*d/u from rfl, add_mul, one_mul, div_mul_cancel₀ _ hu'.ne']
  have heq : x = z ↔ g*d = (z - 1)*u := by
    constructor
    · intro e
      rw [e] at hxu
      linarith only [hxu]
    · intro e
      apply mul_right_cancel₀ hu'.ne'
      linarith only [hxu, e]
  have hrate : z * Real.log 2 * rate57 g d u = z * (u * Real.log x) := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [rate57, mul_assoc, mul_div_cancel₀ _ hlog.ne']
  rw [hrate, ← heq, f57]
  by_cases e : x = z
  · rw [e] at hxu ⊢
    have ht : z * (u * Real.log z) = (z * Real.log z - z + 1) * u + g*d := by
      linarith only [hxu]
    exact ⟨ht.le, iff_of_true ht rfl⟩
  have hdiv : x / z ≠ 1 := mt (div_eq_one_iff_eq hz.ne').mp e
  have h := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hx hz) hdiv) hz
  rw [Real.log_div hx.ne' hz.ne', mul_sub z (x / z), mul_div_cancel₀ _ hz.ne', mul_one] at h
  have ht : z * (u * Real.log x) < (z * Real.log z - z + 1) * u + g*d := by
    linarith only [hxu, mul_lt_mul_of_pos_right h hu']
  exact ⟨ht.le, iff_of_false ht.ne e⟩


open InformationTheory

private theorem rewriteRoot57 : f57 = klFun := by
  funext z
  unfold f57 klFun
  ring

private theorem monoRoot57 : StrictMonoOn klFun (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) continuous_klFun.continuousOn fun z hz ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hz
  rw [deriv_klFun]
  exact Real.log_pos hz

theorem root57 (A : ℝ) (h : 0 < A) : ∃! z : ℝ, 1 < z ∧ f57 z = A := by
  rw [rewriteRoot57]
  have ha : A ∈ Set.Ici (klFun 1) := by
    rw [Set.mem_Ici, klFun_one]
    exact h.le
  obtain ⟨z, hz, hzA⟩ := intermediate_value_Ici (a := 1)
    continuous_klFun.continuousOn tendsto_klFun_atTop ha
  refine ⟨z, ⟨lt_of_le_of_ne hz ?_, hzA⟩, ?_⟩
  · rintro rfl
    rw [klFun_one] at hzA
    exact h.ne hzA
  · intro w hw
    exact monoRoot57.injOn hw.1.le hz (hw.2.trans hzA.symm)

theorem decrease57 (A B x y : ℝ) (ha : 0 < A) (hab : A < B)
    (hx : 1 < x) (hy : 1 < y) (hax : f57 x = A) (hby : f57 y = B) :
    (y-1)/(B+y-1) < (x-1)/(A+x-1) := by
  rw [rewriteRoot57] at hax hby
  have hxy : x < y := (monoRoot57.lt_iff_lt hx.le hy.le).mp (by rwa [hax, hby])
  -- Compare the two secants from (1, 0) without dividing by their lengths.
  have hs := strictConvexOn_klFun.secant_strict_mono_aux1
    (show (1 : ℝ) ∈ Set.Ici 0 by simp)
    (show y ∈ Set.Ici 0 from zero_le_one.trans hy.le) hx hxy
  rw [klFun_one, hax, hby, mul_zero, zero_add] at hs
  apply (div_lt_div_iff₀ (by linarith : 0 < B+y-1) (by linarith : 0 < A+x-1)).mpr
  linarith only [hs]


theorem support57 {g d u r : ℝ} (hg : 0 ≤ g) (hd : 0 ≤ d) (hu : 0 ≤ u) :
    r ≤ rate57 g d u ↔ ∀ z : ℝ, 0 < z → z * Real.log 2 * r ≤ f57 z * u + g*d := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro h z hz
    exact (mul_le_mul_of_nonneg_left h (mul_pos hz h2).le).trans (tangent57 hg hd hu hz).1
  intro h
  rcases hu.eq_or_lt with e|hp
  · subst u
    simp only [rate57, zero_mul, zero_div]
    by_contra! hr
    let y := g*d / (Real.log 2 * r)
    have hy : 0 ≤ y := by unfold y; positivity
    have hh := h (y+1) (by positivity)
    have hk := (div_lt_iff₀ (mul_pos h2 hr)).mp (show g*d / (Real.log 2 * r) < y+1 from
      lt_add_one y)
    linarith only [hh, hk]
  let z := 1 + g*d/u
  have hz : 0 < z := by unfold z; positivity
  have e : g*d = (z-1)*u := by
    unfold z
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hp.ne']
  exact le_of_mul_le_mul_left ((h z hz).trans_eq ((tangent57 hg hd hu hz).2.mpr e).symm)
    (mul_pos hz h2)

theorem concaveRate57 {g d u e v a b : ℝ} (hg : 0 ≤ g) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (he : 0 ≤ e) (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * rate57 g d u + b * rate57 g e v ≤ rate57 g (a*d+b*e) (a*u+b*v) := by
  apply (support57 hg (by positivity) (by positivity)).mpr
  intro z hz
  have h := mul_le_mul_of_nonneg_left (tangent57 hg hd hu hz).1 ha
  have k := mul_le_mul_of_nonneg_left (tangent57 hg he hv hz).1 hb
  linarith only [h, k]

theorem attainableConvex57 {K : ℕ} (g : Fin K → ℝ) (hg : ∀ i, 0 ≤ g i) :
    Convex ℝ (attain57 g) := by
  rintro x ⟨s,⟨hs,hu,hh⟩,hx⟩ y ⟨t,⟨ht,hv,hh'⟩,hy⟩ a b ha hb hab
  refine ⟨(a*s.1+b*t.1, fun i => a*s.2 i+b*t.2 i), ⟨?_,?_,?_⟩, ?_⟩
  · exact add_nonneg (mul_nonneg ha hs) (mul_nonneg hb ht)
  · exact fun i => add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))
  · change a*s.1+b*t.1 + (∑ i, (a*s.2 i+b*t.2 i)) ≤ 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith only [hab, mul_le_mul_of_nonneg_left hh ha, mul_le_mul_of_nonneg_left hh' hb]
  · intro i
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
      (mul_le_mul_of_nonneg_left (hy i) hb)).trans
        (concaveRate57 (hg i) hs (hu i) ht (hv i) ha hb)


theorem compact57 (K : ℕ) : IsCompact {s : Slot57 K | feasible57 s} := by
  have ev (i : Fin K) : Continuous (fun s : Slot57 K => s.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hc : IsClosed {s : Slot57 K | feasible57 s} := by
    unfold feasible57
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_iInter fun i => isClosed_le continuous_const (ev i)).inter
        (isClosed_le (continuous_fst.add (continuous_finsetSum Finset.univ fun i _ => ev i))
          continuous_const))
  refine (isCompact_Icc (a := (0 : Slot57 K)) (b := (1 : Slot57 K))).of_isClosed_subset hc ?_
  rintro s ⟨hd, hu, hsum⟩
  have hnonneg : 0 ≤ ∑ i, s.2 i := Finset.sum_nonneg fun i _ => hu i
  refine ⟨⟨hd, hu⟩, ?_, ?_⟩
  · change s.1 ≤ 1
    linarith
  · intro i
    change s.2 i ≤ 1
    have hi : s.2 i ≤ ∑ j, s.2 j :=
      Finset.single_le_sum (f := s.2) (fun j _ => hu j) (Finset.mem_univ i)
    linarith

theorem closed57 {K : ℕ} (g : Fin K → ℝ) (hg : ∀ i, 0 ≤ g i)
    (supR : ∀ {g d u r : ℝ}, 0 ≤ g → 0 ≤ d → 0 ≤ u →
      (r ≤ rate57 g d u ↔ ∀ z : ℝ, 0 < z → z * Real.log 2 * r ≤ f57 z * u + g*d)) :
    IsClosed (attain57 g) := by
  let S := {s : Slot57 K | feasible57 s}
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (compact57 K)
  let H : Set (S × (Fin K → ℝ)) :=
    {p | ∀ i, ∀ z : ℝ, 0 < z →
      z * Real.log 2 * p.2 i ≤ f57 z * p.1.val.2 i + g i * p.1.val.1}
  have hc : IsClosed H := by
    unfold H
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun z => isClosed_iInter fun _ => ?_
    have hs : Continuous (fun p : S × (Fin K → ℝ) => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact isClosed_le (continuous_const.mul ((continuous_apply i).comp continuous_snd))
      ((continuous_const.mul ((continuous_apply i).comp hs.snd)).add
        (continuous_const.mul hs.fst))
  have heq : attain57 g = Prod.snd '' H := by
    ext r
    constructor
    · rintro ⟨s, hs, hr⟩
      exact ⟨(⟨s, hs⟩, r), fun i => (supR (hg i) hs.1 (hs.2.1 i)).mp (hr i), rfl⟩
    · rintro ⟨⟨s, r⟩, h, rfl⟩
      exact ⟨s.val, s.property, fun i =>
        (supR (hg i) s.property.1 (s.property.2.1 i)).mpr (h i)⟩
  rw [heq]
  exact isClosedMap_snd_of_compactSpace H hc



theorem separate57 {K : ℕ} (g : Fin K → ℝ) (R : ℝ)
    (hc : IsClosed (attain57 g)) (hv : Convex ℝ (attain57 g))
    (hn : (fun _ : Fin K => R) ∉ attain57 g) :
    ∃ l : Fin K → ℝ, (∀ i, 0 ≤ l i) ∧ ∃ b : ℝ, 0 < b ∧
      ∀ s : Slot57 K, feasible57 s → b ≤ lag57 g l R s := by
  obtain ⟨f, u, hsep, hR⟩ := geometric_hahn_banach_closed_point hv hc hn
  let e : Fin K → Fin K → ℝ := fun i j => if j = i then 1 else 0
  let l : Fin K → ℝ := fun i => f (e i)
  have hzero : feasible57 (0 : Slot57 K) := by simp [feasible57]
  have hu : 0 < u := by
    simpa using hsep 0 ⟨0, hzero, by simp [rate57]⟩
  refine ⟨l, ?_, f (fun _ => R) - u, sub_pos.mpr hR, ?_⟩
  · intro i
    by_contra! hi
    have hmem : (u / l i) • e i ∈ attain57 g := by
      refine ⟨0, hzero, ?_⟩
      intro j
      by_cases hj : j = i
      · simpa [e, hj, rate57] using (div_neg_of_pos_of_neg hu hi).le
      · simp [e, hj, rate57]
    have h := hsep _ hmem
    rw [map_smul, smul_eq_mul] at h
    change u / l i * l i < u at h
    rw [div_mul_cancel₀ _ hi.ne] at h
    exact (lt_irrefl u) h
  · intro s hs
    let r : Fin K → ℝ := fun i => rate57 (g i) s.1 (s.2 i)
    have hr : f r < u := hsep r ⟨s, hs, fun _ => le_rfl⟩
    have hdot (v : Fin K → ℝ) : f v = ∑ i, l i * v i := by
      have he : (∑ i, v i • e i) = v := by
        funext j
        simp [Finset.sum_apply, e, mul_ite]
      calc
        f v = f (∑ i, v i • e i) := congrArg f he.symm
        _ = ∑ i, l i * v i := by simp [map_sum, l, mul_comm]
    calc
      f (fun _ => R) - u ≤ f (fun _ => R) - f r := sub_le_sub_left hr.le _
      _ = -(f (r - (fun _ => R))) := by rw [map_sub, neg_sub]
      _ = lag57 g l R s := by rw [hdot]; rfl


theorem rateNonneg57 {g d u : ℝ} (hg : 0 ≤ g) (hd : 0 ≤ d) (hu : 0 ≤ u) :
    0 ≤ rate57 g d u :=
  div_nonneg (mul_nonneg hu (Real.log_nonneg (le_add_of_nonneg_right (by positivity))))
    (Real.log_nonneg (by norm_num))

theorem lagMin57 {K : ℕ} (g l : Fin K → ℝ) (R : ℝ)
    (hg : ∀ i, 0 ≤ g i) (hl : ∀ i, 0 ≤ l i) (hc : IsClosed (attain57 g)) :
    ∃ s : Slot57 K, feasible57 s ∧ ∀ t : Slot57 K, feasible57 t → lag57 g l R s ≤ lag57 g l R t := by
  let S := attain57 g ∩ Set.Ici 0
  let M := fun i => g i / Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS : IsCompact S := by
    refine (isCompact_Icc (a := (0 : Fin K → ℝ)) (b := M)).of_isClosed_subset
      (hc.inter isClosed_Ici) ?_
    rintro r ⟨⟨s, ⟨hd,hu,hb⟩, hr⟩, hlr⟩
    refine ⟨hlr, ?_⟩
    intro i
    have hd1 : s.1 ≤ 1 := (le_add_of_nonneg_right
      (sum_nonneg (s := Finset.univ) (fun j _ => hu j))).trans hb
    have hr1 := (tangent57 (hg i) hd (hu i) zero_lt_one).1
    simp only [f57, Real.log_one, mul_zero, zero_sub, neg_add_cancel, zero_mul,
      one_mul, zero_add] at hr1
    refine (hr i).trans ((le_div_iff₀ h2).mpr ?_)
    rw [mul_comm]
    exact hr1.trans (mul_le_of_le_one_right (hg i) hd1)
  have hmem (s : Slot57 K) (hs : feasible57 s) :
      (fun i => rate57 (g i) s.1 (s.2 i)) ∈ S :=
    ⟨⟨s,hs,fun _ => le_rfl⟩,fun i => rateNonneg57 (hg i) hs.1 (hs.2.1 i)⟩
  let obj := fun r : Fin K → ℝ => - ∑ i, l i * (r i - R)
  have cont : Continuous obj := by unfold obj; fun_prop
  obtain ⟨r, ⟨⟨s,hs,hr⟩,_⟩, hmin⟩ := hS.exists_isMinOn
    ⟨_,hmem 0 (by simp [feasible57])⟩ cont.continuousOn
  refine ⟨s, hs, fun t ht => ?_⟩
  have le : lag57 g l R s ≤ obj r := by
    exact neg_le_neg (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right (hr i) R) (hl i))
  exact le.trans (hmin (hmem t ht))


private theorem equalityMax57 {K : ℕ} (g : Fin K → ℝ) (z : ℝ) (hz : 1 < z)
    (ha : 0 < ∑ i, g i) (s : Slot57 K) :
    (s.1 + (∑ i, s.2 i) = 1 ∧ ∀ i, g i * s.1 = (z - 1) * s.2 i) ↔
      s = alloc57 g z := by
  have hd : 0 < (∑ i, g i) + z - 1 := by linarith only [hz, ha]
  constructor
  · rintro ⟨hfull, hi⟩
    have hsum : (∑ i, g i * s.1) = ∑ i, (z - 1) * s.2 i :=
      Finset.sum_congr rfl (fun i _ => hi i)
    rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum
    have he : s.1 = (z - 1) / ((∑ i, g i) + z - 1) := by
      apply (eq_div_iff hd.ne').mpr
      linarith only [hsum, congrArg (fun x => (z - 1) * x) hfull]
    refine Prod.ext he (funext fun i => ?_)
    apply mul_left_cancel₀ (sub_pos.mpr hz).ne'
    change (z - 1) * s.2 i = (z - 1) * (g i / ((∑ j, g j) + z - 1))
    rw [← hi i, he, ← mul_div_assoc, ← mul_div_assoc, mul_comm (g i)]
  · rintro rfl
    simp only [alloc57]
    constructor
    · rw [← Finset.sum_div, ← add_div, show z - 1 + (∑ i, g i) = (∑ i, g i) + z - 1 by
          ring, div_self hd.ne']
    · intro i
      rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (g i)]

theorem totalMax57 {K : ℕ} (g : Fin K → ℝ) (hg : ∀ i, 0 ≤ g i) (z : ℝ) (hz : 1 < z)
    (he : f57 z = ∑ i, g i) (ha : 0 < ∑ i, g i) (s : Slot57 K) (hs : feasible57 s) :
    z * Real.log 2 * total57 g s ≤ (∑ i, g i) ∧
    (z * Real.log 2 * total57 g s = (∑ i, g i) ↔ s = alloc57 g z) := by
  let L := fun i => z * Real.log 2 * rate57 (g i) s.1 (s.2 i)
  let R := fun i => f57 z * s.2 i + g i * s.1
  have ht (i : Fin K) := tangent57 (hg i) hs.1 (hs.2.1 i) (zero_lt_one.trans hz)
  have hle : ∀ i ∈ Finset.univ, L i ≤ R i := fun i _ => (ht i).1
  have hl : z * Real.log 2 * total57 g s = ∑ i, L i := by
    rw [total57, Finset.mul_sum]
  have hr : (∑ i, R i) = (∑ i, g i) * (s.1 + ∑ i, s.2 i) := by
    unfold R
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, he, mul_add, add_comm]
  have hbound : (∑ i, R i) ≤ ∑ i, g i := by
    rw [hr]
    exact mul_le_of_le_one_right ha.le hs.2.2
  rw [hl, ← equalityMax57 g z hz ha s]
  refine ⟨(Finset.sum_le_sum hle).trans hbound, ?_⟩
  constructor
  · intro h
    have hsum := le_antisymm (Finset.sum_le_sum hle) (hbound.trans_eq h.symm)
    refine ⟨?_, fun i => (ht i).2.mp ((Finset.sum_eq_sum_iff_of_le hle).mp hsum i
      (Finset.mem_univ i))⟩
    apply mul_left_cancel₀ ha.ne'
    rw [← hr, ← hsum, h, mul_one]
  · rintro ⟨hfull, hi⟩
    have hsum := (Finset.sum_eq_sum_iff_of_le hle).mpr (fun i _ => (ht i).2.mpr (hi i))
    rw [hsum, hr, hfull, mul_one]


-- Proposition 3.1. Eq. (10) gives an optimizer, and every optimizer equals it.
-- [REPAIR] SAFE_GENERALIZATION For Eq. (7) we take any nonnegative effective
-- gains with positive sum as in the proposition. No gain needs to be nonzero
-- individually. The selected root is always the one strictly above 1.
def claim_1 : Prop :=
  ∀ (K : ℕ) (g : Fin K → ℝ), (∀ i, 0 ≤ g i) → 0 < (∑ i, g i) →
    ∃ z : ℝ, 1 < z ∧ f57 z = (∑ i, g i) ∧ feasible57 (alloc57 g z) ∧
      ∀ s : Slot57 K, feasible57 s →
        total57 g s ≤ total57 g (alloc57 g z) ∧
        (total57 g s = total57 g (alloc57 g z) → s = alloc57 g z)

-- Lemma 3.1. Scalar concavity in the only two nonconstant coordinates.
-- [REPAIR] SAFE_GENERALIZATION This holds on the whole nonnegative quadrant,
-- including both axes, hence on the time simplex with a given user index.
def claim_2 : Prop :=
  ∀ g d u e v a b : ℝ, 0 ≤ g → 0 ≤ d → 0 ≤ u → 0 ≤ e → 0 ≤ v →
    0 ≤ a → 0 ≤ b → a+b=1 →
    a * rate57 g d u + b * rate57 g e v ≤ rate57 g (a*d+b*e) (a*u+b*v)

-- Lemma 3.2.
def claim_3 : Prop :=
  ∀ A : ℝ, 0 < A → ∃! z : ℝ, 1 < z ∧ f57 z = A

-- Corollary 3.1. Strict decrease on the positive half-line.
def claim_4 : Prop :=
  ∀ A B x y : ℝ, 0 < A → A < B → 1 < x → 1 < y →
    f57 x = A → f57 y = B → (y-1)/(B+y-1) < (x-1)/(A+x-1)

-- Lemma 4.1. The dual minimum is attained, not merely bounded away from zero.
-- [REPAIR] SAFE_GENERALIZATION Nonnegative effective gains suffice. We also
-- allow K = 0, when the target is feasible and every dual value is zero.
def claim_5 : Prop :=
  ∀ (K : ℕ) (g : Fin K → ℝ) (R : ℝ), (∀ i, 0 ≤ g i) → 0 < R →
    ((¬ ∃ s : Slot57 K, feasible57 s ∧ ∀ i, R ≤ rate57 (g i) s.1 (s.2 i)) ↔
      ∃ l : Fin K → ℝ, (∀ i, 0 ≤ l i) ∧ ∃ s : Slot57 K, feasible57 s ∧
        0 < lag57 g l R s ∧ ∀ t : Slot57 K, feasible57 t → lag57 g l R s ≤ lag57 g l R t)

theorem prove_claim_1 : claim_1 := by
  intro K g hg ha
  obtain ⟨z, ⟨hz, he⟩, _⟩ := root57 _ ha
  have d : 0 < (∑ i, g i) + z - 1 := by linarith
  have h0 : feasible57 (alloc57 g z) := by
    unfold feasible57 alloc57
    refine ⟨div_nonneg (sub_nonneg.mpr hz.le) d.le, fun i => div_nonneg (hg i) d.le, ?_⟩
    change (z-1) / ((∑ i, g i) + z - 1) + (∑ i, g i / ((∑ j, g j) + z - 1)) ≤ 1
    rw [← Finset.sum_div, ← add_div, div_le_iff₀ d]
    linarith
  refine ⟨z,hz,he,h0,?_⟩
  intro s hs
  have h := totalMax57 g hg z hz he ha s hs
  have eq := (totalMax57 g hg z hz he ha _ h0).2.mpr rfl
  exact ⟨le_of_mul_le_mul_left (h.1.trans_eq eq.symm)
    (mul_pos (zero_lt_one.trans hz) (Real.log_pos (by norm_num))),
    fun heq => h.2.mp (by rw [heq, eq])⟩

theorem prove_claim_2 : claim_2 := by
  intro g d u e v a b hg hd hu he hv ha hb _
  exact concaveRate57 hg hd hu he hv ha hb

theorem prove_claim_3 : claim_3 := root57

theorem prove_claim_4 : claim_4 := decrease57

theorem prove_claim_5 : claim_5 := by
  intro K g R hg _
  have hc := closed57 g hg support57
  constructor
  · intro hn
    obtain ⟨l,hl,b,hb,hb'⟩ := separate57 g R hc (attainableConvex57 g hg) hn
    obtain ⟨s,hs,hmin⟩ := lagMin57 g l R hg hl hc
    exact ⟨l, hl, s, hs, hb.trans_le (hb' s hs), hmin⟩
  · rintro ⟨l, hl, s, _, hp, hmin⟩ ⟨t,ht,h⟩
    have h' : lag57 g l R t ≤ 0 :=
      neg_nonpos.mpr (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hl i) (sub_nonneg.mpr (h i)))
    exact (hp.trans_le (hmin t ht)).not_ge h'


noncomputable def weighted57 {K : ℕ} (g l : Fin K → ℝ) (s : Slot57 K) : ℝ :=
  ∑ i, l i * rate57 (g i) s.1 (s.2 i)

-- Proposition 4.1 as printed. Nonnegative multipliers include the zero vector.
-- [REPAIR] CONSERVATIVE_NARROWING Use only strictly positive effective gains.
-- [REPAIR] IMPLICIT_GUARD Each 1 + z_i is positive in the logarithm of (18).
-- [REPAIR] CONSERVATIVE_WEAKENING At a zero weight leave the corresponding
-- equation (18) unconstrained. Also require (16)-(17) only if all their
-- denominators are nonzero. The contradiction uses (19) alone.
def claim_6 : Prop :=
  ∀ (K : ℕ) (g l : Fin K → ℝ), 0 < K → (∀ i, 0 < g i) → (∀ i, 0 ≤ l i) →
    ∃ (μ : ℝ) (z : Fin K → ℝ) (s : Slot57 K),
      0 < μ ∧ (∀ i, 0 < 1 + z i) ∧
      (∑ i, (l i * g i) / (1 + z i)) = μ * Real.log 2 ∧
      (∀ i, l i ≠ 0 → Real.log (1 + z i) - z i / (1 + z i) = (μ / l i) * Real.log 2) ∧
      ((∀ i, z i ≠ 0) → (1 + ∑ i, g i / z i) ≠ 0 →
        s.1 = 1 / (1 + ∑ i, g i / z i) ∧
        ∀ i, s.2 i = (g i / z i) / (1 + ∑ j, g j / z j)) ∧
      feasible57 s ∧ ∀ t : Slot57 K, feasible57 t → weighted57 g l t ≤ weighted57 g l s

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  obtain ⟨μ, z, _, hμ, hz, he, _⟩ :=
    h 2 (fun _ => 1) (fun _ => 0) (by norm_num) (fun _ => zero_lt_one) (fun _ => le_rfl)
  have zero : (∑ i, (0 * (1:ℝ)) / (1 + z i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply (div_eq_iff (hz i).ne').mpr
    ring
  exact (mul_pos hμ (Real.log_pos (by norm_num : (1:ℝ) < 2))).ne' (he.symm.trans zero)

end Audit.A10684
