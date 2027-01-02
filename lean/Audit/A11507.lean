import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11507

-- L3059-3068, L5177, L5226-5264.
noncomputable def drA (k ρ : ℝ) : ℝ := 1 + k * (k-1) * ρ
noncomputable def drC (k ρ : ℝ) := drA k ρ ^ (1/k)
noncomputable def drP (k ρ : ℝ) := drA k ρ ^ (-1/(k-1))
noncomputable def drB (k ρ : ℝ) := k*(k-1)*ρ / (2 * drA k ρ)
noncomputable def drS (k : ℝ) := k / (k-1)
noncomputable def drL (k ρ : ℝ) := 1 - (1-drB k ρ) ^ (1-drS k) * drP k ρ
noncomputable def drMass (k ρ u : ℝ) := drB k ρ ^ (1/k) * drC k ρ * u ^ (1/drS k)
noncomputable def drF (k t : ℝ) := (t ^ k - k*t + k - 1) / (k*(k-1))

-- L2969-2989, L3072-3080. x,y are nonnegative likelihood ratios
-- on the high and low outcomes. An absent outcome stays absent.
def drOK (k ρ u x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ u*x + (1-u)*y = 1 ∧ u*drF k x + (1-u)*drF k y ≤ ρ
noncomputable def drValues (k ρ u : ℝ) : Set ℝ :=
  {w | ∃ x y : ℝ, drOK k ρ u x y ∧ w = u*x}
noncomputable def drRisk (k ρ u : ℝ) := sSup (drValues k ρ u)

-- L5189-5209. Encode 0 and M by false and true. The robust loss
-- of Z is M times the largest attainable high-outcome mass (supremum).
noncomputable def drLaw (n : ℕ) (u : ℝ) (z : Fin n → Bool) : ℝ :=
  ∏ i, if z i then u else 1-u
noncomputable def drOverlap (n : ℕ) (u v : ℝ) :=
  ∑ z : Fin n → Bool, min (drLaw n u z) (drLaw n v z)
noncomputable def drError (n : ℕ) (k ρ M : ℝ) (g : (Fin n → Bool) → ℝ) (u : ℝ) :=
  ∑ z : Fin n → Bool, drLaw n u z * |g z - M * drRisk k ρ u|
noncomputable def drMinimax (n : ℕ) (k ρ M : ℝ) :=
  ⨅ g : (Fin n → Bool) → ℝ, ⨆ u : Set.Icc (0 : ℝ) 1, drError n k ρ M g u
noncomputable def drD (n : ℕ) (p : ℝ) :=
  min (Real.sqrt (p*(1-p)/(8*n))) (min ((1-p)/2) p)
noncomputable def drSmall (n : ℕ) (k ρ : ℝ) :=
  min (1/(4*(n:ℝ))) (min (drP k ρ) (drL k ρ))

-- [REPAIR] IMPLICIT_GUARD: Positive sample size is implicit in the
-- displayed reciprocal sample sizes. The family k > 1 is fixed at L5177.
def claim_1 : Prop :=
  ∀ (n : ℕ) (k ρ M : ℝ), 0 < n → 1 < k → 0 < ρ → 0 < M →
  M * max (drD n (drP k ρ) / (8 * drS k * drP k ρ))
    (drMass k ρ (drSmall n k ρ) / 8) ≤ drMinimax n k ρ M

lemma drParams {k ρ : ℝ} (hk : 1 < k) (hr : 0 < ρ) :
    1 < drA k ρ ∧ 0 < drP k ρ ∧ drP k ρ < 1 ∧ 1 < drS k ∧
    0 < drB k ρ ∧ drB k ρ < 1 ∧ drP k ρ ^ (k-1) * drA k ρ = 1 ∧
    0 < drL k ρ ∧ drL k ρ < 1 ∧
    (1-drL k ρ) ^ (k-1) * ((1-drB k ρ) * drA k ρ) = 1 := by
  have hkm := sub_pos.mpr hk
  have ht := mul_pos (mul_pos (zero_lt_one.trans hk) hkm) hr
  have ha : 1 < drA k ρ := lt_add_of_pos_right 1 ht
  have ha0 := zero_lt_one.trans ha
  have hd : 0 < 2 * drA k ρ := mul_pos (by norm_num) ha0
  have hb : 0 < drB k ρ := div_pos ht hd
  have hb1 : drB k ρ < 1 := by
    rw [drB, div_lt_one hd, drA]
    linarith only [ht]
  have hba : 1 < (1-drB k ρ) * drA k ρ := by
    have he : drB k ρ * (2 * drA k ρ) = drA k ρ - 1 := by
      rw [drB, div_mul_cancel₀ _ hd.ne', drA]
      ring
    linarith only [ha, he]
  have hs : 1 < drS k := (one_lt_div hkm).mpr (by linarith)
  have hexp : 1 - drS k = -1 / (k-1) := by
    rw [drS, eq_div_iff hkm.ne', sub_mul, one_mul, div_mul_cancel₀ _ hkm.ne']
    ring
  have hl : 1 - drL k ρ = ((1-drB k ρ) * drA k ρ) ^ (-1 / (k-1)) := by
    rw [drL, sub_sub_cancel, hexp, drP, Real.mul_rpow (sub_nonneg.mpr hb1.le) ha0.le]
  have aux (z : ℝ) (hz : 1 < z) :
      0 < z ^ (-1 / (k-1)) ∧ z ^ (-1 / (k-1)) < 1 ∧
      (z ^ (-1 / (k-1))) ^ (k-1) * z = 1 := by
    have hz0 := zero_lt_one.trans hz
    refine ⟨Real.rpow_pos_of_pos hz0 _,
      Real.rpow_lt_one_of_one_lt_of_neg hz (div_neg_of_neg_of_pos (by norm_num) hkm), ?_⟩
    rw [← Real.rpow_mul hz0.le, div_mul_cancel₀ _ hkm.ne',
      Real.rpow_neg_one, inv_mul_cancel₀ hz0.ne']
  obtain ⟨hp, hp1, hpa⟩ := aux _ ha
  obtain ⟨hl0, hl1, hla⟩ := aux _ hba
  rw [← hl] at hl0 hl1 hla
  exact ⟨ha, hp, hp1, hs, hb, hb1, hpa, by linarith only [hl1], sub_pos.mp hl0, hla⟩

lemma drOK_iff {k ρ u x y : ℝ} (hk : 1 < k) :
    drOK k ρ u x y ↔ 0 ≤ x ∧ 0 ≤ y ∧ u*x + (1-u)*y = 1 ∧
    u*x^k + (1-u)*y^k ≤ drA k ρ := by
  unfold drOK drF drA
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hn => ?_
  have hd := mul_pos (zero_lt_one.trans hk) (sub_pos.mpr hk)
  have he : k * (u*x + (1-u)*y) = k := by rw [hn, mul_one]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ hd]
  constructor <;> intro h <;> linarith only [he, h]

lemma drVals {k ρ u : ℝ} (hk : 1 < k) (hr : 0 < ρ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (drValues k ρ u).Nonempty ∧ BddAbove (drValues k ρ u) ∧
    0 ≤ drRisk k ρ u ∧ drRisk k ρ u ≤ 1 := by
  have hmem : u ∈ drValues k ρ u := by
    refine ⟨1, 1, (drOK_iff hk).mpr ⟨zero_le_one, zero_le_one, ?_, ?_⟩, (mul_one u).symm⟩
    · ring
    · rw [Real.one_rpow, mul_one, mul_one]
      linarith only [(drParams hk hr).1]
  have htop : ∀ w ∈ drValues k ρ u, w ≤ 1 := by
    rintro w ⟨x, y, hok, rfl⟩
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu.2) hok.2.1)).trans_eq
      hok.2.2.1
  have hb : BddAbove (drValues k ρ u) := ⟨1, htop⟩
  exact ⟨⟨u, hmem⟩, hb, hu.1.trans (le_csSup hb hmem), csSup_le ⟨u, hmem⟩ htop⟩

lemma drZero {k ρ : ℝ} (hk : 1 < k) (hr : 0 < ρ) : drRisk k ρ 0 = 0 := by
  obtain ⟨hne, _, hnn, _⟩ := drVals hk hr (u := 0) ⟨le_rfl, zero_le_one⟩
  refine le_antisymm (csSup_le hne ?_) hnn
  rintro w ⟨x, y, _, rfl⟩
  exact (zero_mul x).le

lemma drOne {k ρ : ℝ} (hk : 1 < k) (hr : 0 < ρ) : drRisk k ρ (drP k ρ) = 1 := by
  obtain ⟨_, hp, hp1, _, _, _, hpa, _⟩ := drParams hk hr
  obtain ⟨_, hb, _, ht⟩ := drVals hk hr (u := drP k ρ) ⟨hp.le, hp1.le⟩
  refine le_antisymm ht (le_csSup hb ?_)
  refine ⟨(drP k ρ)⁻¹, 0, (drOK_iff hk).mpr ⟨(inv_pos.mpr hp).le, le_rfl, ?_, ?_⟩,
    (mul_inv_cancel₀ hp.ne').symm⟩
  · rw [mul_inv_cancel₀ hp.ne', mul_zero, add_zero]
  · rw [Real.rpow_sub_one hp.ne', div_mul_eq_mul_div, div_eq_iff hp.ne', one_mul] at hpa
    rw [Real.inv_rpow hp.le, Real.zero_rpow (zero_lt_one.trans hk).ne', mul_zero, add_zero,
      ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hp k), mul_comm (drA k ρ)]
    exact hpa.ge

-- Apply Young's inequality to p*x and 1. Scaling by u/p works even at u = 0.
lemma drUpper {k ρ u : ℝ} (hk : 1 < k) (hr : 0 < ρ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    drRisk k ρ u ≤ 1 - (drP k ρ-u)/(drS k * drP k ρ) := by
  obtain ⟨_, hp, _, _, _, _, hpa, _⟩ := drParams hk hr
  have hc : Real.HolderConjugate k (drS k) := Real.HolderConjugate.conjExponent hk
  refine csSup_le (drVals hk hr hu).1 ?_
  rintro w ⟨x, y, hok, rfl⟩
  obtain ⟨hx, hy, _, hm⟩ := (drOK_iff hk).mp hok
  have hmx : u * x^k ≤ drA k ρ :=
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu.2) (Real.rpow_nonneg hy k))).trans hm
  have hY := Real.young_inequality_of_nonneg (mul_nonneg hp.le hx) zero_le_one hc
  rw [mul_one, Real.one_rpow] at hY
  calc
    u*x = u / drP k ρ * (drP k ρ * x) := by rw [← mul_assoc, div_mul_cancel₀ u hp.ne']
    _ ≤ u / drP k ρ * ((drP k ρ * x)^k / k + 1 / drS k) :=
      mul_le_mul_of_nonneg_left hY (div_nonneg hu.1 hp.le)
    _ = drP k ρ ^ (k-1) * (u * x^k) / k + u / (drS k * drP k ρ) := by
      rw [Real.mul_rpow hp.le hx, Real.rpow_sub_one hp.ne']
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ drP k ρ ^ (k-1) * drA k ρ / k + u / (drS k * drP k ρ) :=
      add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmx (Real.rpow_nonneg hp.le _)) (zero_lt_one.trans hk).le) le_rfl
    _ = 1 - (drP k ρ-u)/(drS k * drP k ρ) := by
      have hdiv : drP k ρ / (drS k * drP k ρ) = 1 / drS k := by
        simpa only [one_mul] using mul_div_mul_right 1 (drS k) hp.ne'
      rw [hpa, sub_div, hdiv, one_div, one_div]
      linarith only [hc.inv_add_inv_eq_one]

-- A probability u carrying mass w contributes u * (w/u)^k to the moment.
private lemma drMassCost {u w k c : ℝ} (hu : 0 < u) (hw : 0 ≤ w)
    (h : w ^ k ≤ u ^ (k-1) * c) : u * (w/u) ^ k ≤ c := by
  rw [Real.rpow_sub_one hu.ne', div_mul_eq_mul_div₀, le_div_iff₀ hu] at h
  rw [Real.div_rpow hw hu.le k, ← mul_div_assoc, div_le_iff₀ (Real.rpow_pos_of_pos hu k),
    mul_comm u, mul_comm c]
  exact h

lemma drLower {k ρ d : ℝ} (hk : 1 < k) (hr : 0 < ρ) (hd : 0 < d)
    (hp : d ≤ drP k ρ) (hl : d ≤ drL k ρ) : drMass k ρ d ≤ drRisk k ρ d := by
  obtain ⟨ha, _, hp1, _, hb, hb1, hpk, _, hl1, hlk⟩ := drParams hk hr
  have ha0 : 0 < drA k ρ := zero_lt_one.trans ha
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hk1 : 0 ≤ k-1 := sub_nonneg.mpr hk.le
  have hd1 : 0 < 1-d := sub_pos.mpr (hp.trans_lt hp1)
  let m := drMass k ρ d
  have hm0 : 0 ≤ m := by
    unfold m drMass drC
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg ha0.le _))
      (Real.rpow_nonneg hd.le _)
  have hm : m ^ k = d ^ (k-1) * (drB k ρ * drA k ρ) := by
    have he : 1 / drS k * k = k-1 := by
      rw [drS, one_div_div, div_mul_cancel₀ _ hk0.ne']
    unfold m drMass drC
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg ha0.le _))
          (Real.rpow_nonneg hd.le _),
      Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg ha0.le _),
      ← Real.rpow_mul hd.le, he, one_div k, Real.rpow_inv_rpow hb.le hk0.ne',
      Real.rpow_inv_rpow ha0.le hk0.ne', mul_comm]
  have hm1 : m ≤ 1 := by
    apply (Real.rpow_le_rpow_iff hm0 zero_le_one hk0).mp
    rw [Real.one_rpow, hm]
    calc
      _ ≤ drP k ρ ^ (k-1) * (drB k ρ * drA k ρ) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.le hp hk1) (mul_nonneg hb.le ha0.le)
      _ = drB k ρ := by rw [mul_left_comm, hpk, mul_one]
      _ ≤ 1 := hb1.le
  have hrest : 0 ≤ 1-m := sub_nonneg.mpr hm1
  have hlow : (1-m)^k ≤ (1-d)^(k-1) * ((1-drB k ρ) * drA k ρ) := by
    calc
      _ ≤ 1 := Real.rpow_le_one hrest (sub_le_self _ hm0) hk0.le
      _ = (1-drL k ρ)^(k-1) * ((1-drB k ρ) * drA k ρ) := hlk.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (sub_nonneg.mpr hl1.le) (sub_le_sub_left hl 1) hk1)
        (mul_nonneg (sub_nonneg.mpr hb1.le) ha0.le)
  have hval : m ∈ drValues k ρ d := by
    refine ⟨m/d, (1-m)/(1-d), (drOK_iff hk).mpr
      ⟨div_nonneg hm0 hd.le, div_nonneg hrest hd1.le, ?_, ?_⟩, ?_⟩
    · rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd.ne',
        ← mul_div_assoc, mul_div_cancel_left₀ _ hd1.ne']
      ring
    · calc
        _ ≤ drB k ρ * drA k ρ + (1-drB k ρ) * drA k ρ :=
          add_le_add (drMassCost hd hm0 hm.le) (drMassCost hd1 hrest hlow)
        _ = _ := by ring
    · rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd.ne']
  exact le_csSup (drVals (u := d) hk hr ⟨hd.le, hp.trans hp1.le⟩).2.1 hval

-- The ordered iid sample in L5201-5209. Expanding a power includes every word.
lemma drLawNN (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (z : Fin n → Bool) :
    0 ≤ drLaw n u z := by
  unfold drLaw
  apply Finset.prod_nonneg
  intro i _
  split
  · exact hu.1
  · exact sub_nonneg.mpr hu.2

lemma drLawSum (n : ℕ) (u : ℝ) : (∑ z : Fin n → Bool, drLaw n u z) = 1 := by
  simpa [drLaw, Fintype.sum_bool] using
    (Fintype.sum_pow (fun b : Bool => if b then u else 1-u) n).symm

lemma drAff (n : ℕ) {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    (∑ z : Fin n → Bool, Real.sqrt (drLaw n u z * drLaw n v z)) =
      (Real.sqrt (u*v) + Real.sqrt ((1-u)*(1-v)))^n := by
  let f := fun b : Bool => (if b then u else 1-u) * (if b then v else 1-v)
  have hf : ∀ b, 0 ≤ f b := by
    intro b
    cases b
    · exact mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2)
    · exact mul_nonneg hu.1 hv.1
  calc
    _ = ∑ z : Fin n → Bool, ∏ i, Real.sqrt (f (z i)) := by
      refine Finset.sum_congr rfl ?_
      intro z _
      unfold drLaw
      rw [← Finset.prod_mul_distrib]
      exact Real.sqrt_prod Finset.univ (x := fun i => f (z i)) (fun i _ => hf (z i))
    _ = _ := by
      simpa [Fintype.sum_bool, f] using
        (Fintype.sum_pow (fun b : Bool => Real.sqrt (f b)) n).symm

-- The all-false word alone contributes at least (1-d)^n to the overlap.
lemma drFar {n : ℕ} {d : ℝ} (hn : 0 < n) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (hh : d ≤ 1/(4*(n:ℝ))) : 1/2 ≤ drOverlap n 0 d := by
  have hnd := (le_div_iff₀ (by positivity : 0 < 4*(n:ℝ))).mp hh
  have hp : (1:ℝ)/2 ≤ (1-d)^n := by
    have hb := one_add_mul_sub_le_pow (a := 1-d) (by linarith [hd.2]) n
    linarith only [hnd, hb]
  let z₀ : Fin n → Bool := fun _ => false
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  unfold drOverlap
  refine le_trans ?_ (Finset.single_le_sum (f := fun z => min (drLaw n 0 z) (drLaw n d z))
    (fun z _ => le_min (drLawNN n h0 z) (drLawNN n hd z)) (Finset.mem_univ z₀))
  apply le_min
  · norm_num [drLaw, z₀]
  · simpa [drLaw, z₀] using hp

-- Bound the squared difference of square roots without dividing by a mass.
private lemma drNearSq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * (x + y - 2 * Real.sqrt (x*y)) ≤ (x-y)^2 := by
  calc
    _ = x * (Real.sqrt x - Real.sqrt y)^2 := by
      rw [sub_sq', Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_mul hx, mul_assoc (2 : ℝ)]
    _ ≤ (Real.sqrt x + Real.sqrt y)^2 * (Real.sqrt x - Real.sqrt y)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
      linarith only [hy, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
    _ = _ := by
      rw [← mul_pow, ← sq_sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]

private lemma drNearMin {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    12 * Real.sqrt (x*y) ≤ 4 * (x+y) + 5 * min x y := by
  rw [Real.sqrt_mul hx]
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    linarith only [Real.sq_sqrt hx, Real.sq_sqrt hy,
      sq_nonneg (2 * Real.sqrt y - 3 * Real.sqrt x)]
  · rw [min_eq_right h]
    linarith only [Real.sq_sqrt hx, Real.sq_sqrt hy,
      sq_nonneg (2 * Real.sqrt x - 3 * Real.sqrt y)]

-- Compare p to p-d. The affinity of their product laws is at least 7/8.
lemma drNear {n : ℕ} {p d : ℝ} (hp : 0 < p) (hp1 : p < 1) (hd : 0 ≤ d) (hdp : d ≤ p)
    (hd2 : 4*(n:ℝ)*d^2 ≤ p*(1-p)) : 1/2 ≤ drOverlap n p (p-d) := by
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le, hp1.le⟩
  have hq : p-d ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hdp, (sub_le_self p hd).trans hp1.le⟩
  let a := Real.sqrt (p*(p-d)) + Real.sqrt ((1-p)*(1-(p-d)))
  have ha : 0 ≤ a := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hcost : p*(1-p) * (2*(1-a)) ≤ d^2 := by
    dsimp only [a]
    have h := sub_nonneg.mpr hp1.le
    linarith only [mul_le_mul_of_nonneg_left (drNearSq hp.le hq.1) h,
      mul_le_mul_of_nonneg_left (drNearSq h (sub_nonneg.mpr hq.2)) hp.le]
  have hpow : 7/8 ≤ a^n := by
    refine le_trans ?_ (one_add_mul_sub_le_pow (show -1 ≤ a by linarith only [ha]) n)
    apply le_of_mul_le_mul_left _ (mul_pos hp (sub_pos.mpr hp1))
    linarith only [hd2, mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg n)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    drNearMin (drLawNN n hp' z) (drLawNN n hq z)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, drLawSum, drLawSum, drAff n hp' hq] at hsum
  dsimp only [a] at hpow
  unfold drOverlap
  linarith only [hpow, hsum]

-- Every estimator is bounded on the finite sample space. The same
-- bound plus M controls its expected error uniformly in the parameter.
lemma drEndBound {n : ℕ} {k ρ M : ℝ} (hk : 1 < k) (hr : 0 < ρ) (hM : 0 < M)
    (g : (Fin n → Bool) → ℝ) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 => drError n k ρ M g t) := by
  obtain ⟨K, hK⟩ := (Set.finite_range fun z => |g z|).bddAbove
  refine ⟨K + M, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨_, _, h0, h1⟩ := drVals hk hr t.property
  change drError n k ρ M g t ≤ K + M
  unfold drError
  calc
    _ ≤ ∑ z, drLaw n t z * (K + M) := by
      refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (drLawNN n t.property z)
      have hg : |g z| ≤ K := hK (Set.mem_range_self z)
      refine (abs_sub _ _).trans (add_le_add hg ?_)
      rw [abs_of_nonneg (mul_nonneg hM.le h0)]
      exact mul_le_of_le_one_right hM.le h1
    _ = _ := by rw [← Finset.sum_mul, drLawSum, one_mul]

-- The triangle inequality applies at each ordered sample. Weight it
-- by the smaller of the two likelihoods before summing.
lemma drEndPair {n : ℕ} {k ρ M u v w : ℝ} (hk : 1 < k) (hr : 0 < ρ) (hM : 0 < M)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (ho : 1/2 ≤ drOverlap n u v) (hw : w ≤ |drRisk k ρ u - drRisk k ρ v|) :
    M * (w / 8) ≤ drMinimax n k ρ M := by
  unfold drMinimax
  refine le_ciInf fun g => ?_
  have hb := drEndBound hk hr hM g
  have hs : drOverlap n u v * (M * |drRisk k ρ u - drRisk k ρ v|) ≤
      drError n k ρ M g u + drError n k ρ M g v := by
    unfold drOverlap drError
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have ht : M * |drRisk k ρ u - drRisk k ρ v| ≤
        |g z - M * drRisk k ρ u| + |g z - M * drRisk k ρ v| := by
      have h := abs_sub_le (M * drRisk k ρ u) (g z) (M * drRisk k ρ v)
      rw [← mul_sub, abs_mul, abs_of_pos hM, abs_sub_comm (M * drRisk k ρ u) (g z)] at h
      exact h
    refine (mul_le_mul_of_nonneg_left ht (le_min (drLawNN n hu z) (drLawNN n hv z))).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  have h0 := mul_nonneg hM.le (abs_nonneg (drRisk k ρ u - drRisk k ρ v))
  have h := ((mul_le_mul_of_nonneg_right ho h0).trans hs).trans
    (add_le_add (le_ciSup hb ⟨u, hu⟩) (le_ciSup hb ⟨v, hv⟩))
  linarith only [h, h0, mul_le_mul_of_nonneg_left hw hM.le]

theorem prove_claim_1 : claim_1 := by
  intro n k ρ M hn hk hr hM
  obtain ⟨_, hp, hp1, _, _, _, _, hL, _, _⟩ := drParams hk hr
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [mul_max_of_nonneg _ _ hM.le]
  apply max_le
  · let p := drP k ρ
    let d := drD n p
    have hd : 0 ≤ d := by
      unfold d drD
      exact le_min (Real.sqrt_nonneg _)
        (le_min (div_nonneg (sub_nonneg.mpr hp1.le) (by norm_num)) hp.le)
    have hdp : d ≤ p := (min_le_right _ _).trans (min_le_right _ _)
    have hd2 : 4*(n:ℝ)*d^2 ≤ p*(1-p) := by
      have hden : 0 < 8*(n:ℝ) := by positivity
      have hprod : 0 ≤ p*(1-p) := mul_nonneg hp.le (sub_nonneg.mpr hp1.le)
      have hsq : d ≤ Real.sqrt (p*(1-p)/(8*n)) := min_le_left _ _
      have h := (Real.le_sqrt hd (div_nonneg hprod hden.le)).mp hsq
      linarith only [(le_div_iff₀ hden).mp h, hprod]
    have hv : p-d ∈ Set.Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr hdp, (sub_le_self _ hd).trans hp1.le⟩
    have hq := drUpper hk hr hv
    change drRisk k ρ (p-d) ≤ 1 - (p-(p-d))/(drS k * p) at hq
    rw [sub_sub_cancel] at hq
    change M * (d / (8 * drS k * p)) ≤ _
    rw [mul_assoc (8:ℝ), mul_comm (8:ℝ), ← div_div]
    refine drEndPair hk hr hM ⟨hp.le, hp1.le⟩ hv (drNear hp hp1 hd hdp hd2) ?_
    refine le_trans ?_ (le_abs_self _)
    rw [drOne hk hr]
    exact le_sub_comm.mp hq
  · let d := drSmall n k ρ
    have hd : 0 < d := by
      unfold d drSmall
      exact lt_min (by positivity) (lt_min hp hL)
    have hdn : d ≤ 1/(4*(n:ℝ)) := min_le_left _ _
    have hdp : d ≤ drP k ρ := (min_le_right _ _).trans (min_le_left _ _)
    have hdl : d ≤ drL k ρ := (min_le_right _ _).trans (min_le_right _ _)
    have hv : d ∈ Set.Icc (0:ℝ) 1 := ⟨hd.le, hdp.trans hp1.le⟩
    refine drEndPair hk hr hM (u := 0) ⟨le_rfl, zero_le_one⟩ hv (drFar hn hv hdn) ?_
    rw [drZero hk hr, abs_sub_comm, sub_zero]
    exact (drLower hk hr hd hdp hdl).trans (le_abs_self _)

end Audit.A11507
