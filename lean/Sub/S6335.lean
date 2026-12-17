import Mathlib
import Audit.A3651

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6335

open Audit.A3651
open Finset
open scoped BigOperators Classical

-- ============================================================
-- Part 1: Algebraic & Gram Helpers for the Lasso Path
-- ============================================================

private lemma lsrSign_sq_eq_one {x : ℝ} (hx : x ≠ 0) : lsrSign x * lsrSign x = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · simp [lsrSign, h]
  · simp [lsrSign, h, not_lt.mpr h.le]

private lemma lsrSign_abs_eq_one {x : ℝ} (hx : x ≠ 0) : |lsrSign x| = 1 := by
  rcases lt_or_gt_of_ne hx with h | h
  · simp [lsrSign, h]
  · simp [lsrSign, h, not_lt.mpr h.le]

private lemma lsrSign_mul_eq_self {x C : ℝ} (hC : 0 < C) (hx : |x| = C) :
    x = C * lsrSign x := by
  have hne : x ≠ 0 := abs_pos.mp (hx.symm ▸ hC)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_of_neg h] at hx
    simp [lsrSign, h, ← hx]
  · rw [abs_of_pos h] at hx
    simp [lsrSign, h, not_lt.mpr h.le, ← hx]

private lemma lsrSign_eq_of_eq_mul_pos {x s C : ℝ} (hC : 0 < C) (hs : |s| = 1) (hx : x = C * s) :
    lsrSign x = s := by
  rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
  · have hp : 0 < x := by linarith
    simp [lsrSign, hp, not_lt.mpr hp.le]
  · have hn : x < 0 := by linarith
    simp [lsrSign, hn]

private lemma lsrFaceSign' {n m : ℕ} {X : lsrX n m} {A : lsrA m} {c g : lsrV m}
    (ha : lsrFace (lsrFlip X (lsrSigns c)) A g) {j : Fin m} (hj : j ∈ A) :
    |lsrSign (c j)| = 1 := lsrFaceSign ha hj

private lemma lsrCorr_ray {n m : ℕ} (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) (k : ℕ)
    (t : ℝ) (j : Fin m) :
    lsrCorr X (y - lsrFit X (rqB X y P k t)) j =
      lsrCC X y P k j - t * lsrDot (X j) (lsrStepDir X (lsrCC X y P k) (P.B k) (P.g k)) := by
  unfold rqB lsrCC lsrCorr lsrDrift lsrStepDir
  rw [lsrFitRay, lsrFitD, lsrRay, ← sub_sub, lsrDotSub, lsrDotScaleR]
  rfl

private lemma lsrActive_dot_stepDir {n m : ℕ} {X : lsrX n m} {c g : lsrV m} {A : lsrA m}
    (ha : lsrFace (lsrFlip X (lsrSigns c)) A g) {j : Fin m} (hj : j ∈ A) :
    lsrDot (X j) (lsrStepDir X c A g) = lsrSign (c j) * lsrGauge A g := by
  have heq := lsrEqual ha hj
  change lsrDot (lsrScale (lsrSign (c j)) (X j)) (lsrStepDir X c A g) = lsrGauge A g at heq
  rw [lsrDotScale] at heq
  have hs : |lsrSign (c j)| = 1 := lsrFaceSign ha hj
  have hsq : lsrSign (c j) * lsrSign (c j) = 1 := by
    rw [← sq, ← sq_abs, hs]; norm_num
  calc lsrDot (X j) (lsrStepDir X c A g)
      = lsrSign (c j) * (lsrSign (c j) * lsrDot (X j) (lsrStepDir X c A g)) := by
          rw [← mul_assoc, hsq, one_mul]
    _ = lsrSign (c j) * lsrGauge A g := by rw [heq]

private lemma lsrDrop_gram_gt_one {n m : ℕ} {X : lsrX n m} {Y : lsrX n m}
    {I : lsrA m} {p q : lsrV m} {j : Fin m} {c : lsrV m}
    (hx : lsrDesign X) (hY : Y = lsrFlip X (lsrSigns c))
    (hj : j ∉ I) (hq : lsrFace Y (insert j I) q)
    (hp : ∀ i ∈ I, lsrDot (Y i) (lsrMix Y I p) = 1)
    (hqneg : q j < 0) :
    1 < lsrDot (Y j) (lsrMix Y I p) := by
  let w := lsrMix Y (insert j I) q - lsrMix Y I p
  have h0 : ∀ i ∈ I, lsrDot (Y i) w = 0 := by
    intro i hi
    unfold w
    rw [lsrDotSub, hq.gram i (mem_insert_of_mem hi), hp i hi, sub_self]
  have hw_ne : w ≠ 0 := by
    intro h0w
    have hmix : lsrMix Y (insert j I) q =
        lsrMix Y (insert j I) (fun i => if i ∈ I then p i else 0) := by
      have h1 : lsrMix Y (insert j I) q = lsrMix Y I p := sub_eq_zero.mp h0w
      rw [h1]
      funext r
      unfold lsrMix
      rw [sum_insert hj]
      simp only [hj, ↓reduceIte, zero_mul, zero_add]
      apply sum_congr rfl
      intro i hi
      simp [hi]
    rw [hY] at hmix hq
    have heq := lsrFaceInject hx hq hmix j (mem_insert_self j I)
    simp [hj] at heq
    linarith
  have hw_pos : 0 < lsrLoss w := by
    apply lt_of_le_of_ne (lsrZero w)
    intro e
    exact hw_ne (lsrLossZero w e.symm)
  have he : lsrLoss w = q j * lsrDot (Y j) w := by
    change lsrDot (lsrMix Y (insert j I) q - lsrMix Y I p) w = _
    rw [lsrDotSubL, lsrDotMix, lsrDotMix, sum_insert hj,
        sum_eq_zero (f := fun i => q i * lsrDot (Y i) w) (fun i hi => by simp [h0 i hi]),
        sum_eq_zero (f := fun i => p i * lsrDot (Y i) w) (fun i hi => by simp [h0 i hi])]
    ring
  have hdot_neg : lsrDot (Y j) w < 0 := by nlinarith
  have hdot_eq : lsrDot (Y j) w = 1 - lsrDot (Y j) (lsrMix Y I p) := by
    unfold w
    rw [lsrDotSub, hq.gram j (mem_insert_self j I)]
  linarith

-- ============================================================
-- Part 2: Segment Correlation Bounds and Step-by-Step Invariant
-- ============================================================

private lemma lsrGamma_le_div {n m : ℕ} {X : lsrX n m} {c g : lsrV m} {A : lsrA m} {C γ : ℝ}
    (hC : 0 < C) (hsup : lsrSup c C)
    (ha : lsrFace (lsrFlip X (lsrSigns c)) A g)
    (hnext : lsrNext X c A C g γ)
    (hdrop : ∀ i ∈ lsrActive c C \ A,
      lsrGauge A g < lsrSign (c i) * lsrDot (X i) (lsrStepDir X c A g)) :
    γ ≤ C / lsrGauge A g := by
  set a := lsrGauge A g
  have ha_pos : 0 < a := lsrGaugePos ha
  rcases hnext with ⟨⟨i, hi_hit⟩, hmin⟩ | ⟨_, hγ⟩
  · have hi_not : i ∉ A := hi_hit.1
    set α := lsrDot (X i) (lsrStepDir X c A g)
    have hci : |c i| ≤ C := hsup.1 i
    by_cases hact : |c i| = C
    · have hi_mem : i ∈ lsrActive c C \ A :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ i, hact⟩, hi_not⟩
      have hgt : a < lsrSign (c i) * α := hdrop i hi_mem
      have hne : c i ≠ 0 := abs_pos.mp (hact.symm ▸ hC)
      have hs_abs : |-lsrSign (c i)| = 1 := by rw [abs_neg]; exact lsrSign_abs_eq_one hne
      have hnum : C - (-lsrSign (c i)) * c i = 2 * C := by
        have h1 := rrSignDot (c i)
        rw [hact] at h1
        linarith
      have hden : a - (-lsrSign (c i)) * α = a + lsrSign (c i) * α := by ring
      have hden_pos : 2 * a < a + lsrSign (c i) * α := by linarith
      set z := (C - (-lsrSign (c i)) * c i) / (a - (-lsrSign (c i)) * α)
      have hz_pos : 0 < z := by
        unfold z; rw [hnum, hden]; exact div_pos (by linarith) (by linarith)
      have hhit_z : lsrHit X c A C g i z :=
        ⟨hi_not, hz_pos, -lsrSign (c i), hs_abs, by rw [hden]; linarith, rfl⟩
      have hγz : γ ≤ z := hmin i z hhit_z
      have hz_le : z ≤ C / a := by
        unfold z
        rw [hnum, hden, div_le_div_iff₀ (by linarith) ha_pos]
        nlinarith
      exact hγz.trans hz_le
    · have hlt : |c i| < C := lt_of_le_of_ne hci hact
      have hci_lo : -C < c i := (abs_lt.mp hlt).1
      have hci_hi : c i < C := (abs_lt.mp hlt).2
      by_cases hΔ : (C / a) * α ≤ c i
      · have hden_pos : 0 < a - 1 * α := by
          have h1 : C - c i > 0 := by linarith
          have h2 : (C / a) * (a - α) = C - (C / a) * α := by field_simp [ha_pos.ne']
          have h3 : 0 < (C / a) * (a - α) := by linarith
          have h4 : 0 < C / a := div_pos hC ha_pos
          nlinarith
        set z := (C - 1 * c i) / (a - 1 * α)
        have hz_pos : 0 < z := div_pos (by linarith) hden_pos
        have hhit_z : lsrHit X c A C g i z :=
          ⟨hi_not, hz_pos, 1, by norm_num, hden_pos.ne', rfl⟩
        have hγz : γ ≤ z := hmin i z hhit_z
        have hz_le : z ≤ C / a := by
          unfold z
          rw [div_le_div_iff₀ hden_pos ha_pos]
          have h2 : C * α ≤ c i * a := by
            have := mul_le_mul_of_nonneg_right hΔ ha_pos.le
            rw [mul_right_comm, div_mul_cancel₀ _ ha_pos.ne'] at this
            exact this
          linarith
        exact hγz.trans hz_le
      · push Not at hΔ
        have hden_pos : 0 < a - (-1) * α := by
          have h1 : C + c i > 0 := by linarith
          have h2 : (C / a) * (a + α) = C + (C / a) * α := by field_simp [ha_pos.ne']
          have h3 : 0 < (C / a) * (a + α) := by linarith
          have h4 : 0 < C / a := div_pos hC ha_pos
          nlinarith
        set z := (C - (-1) * c i) / (a - (-1) * α)
        have hz_pos : 0 < z := div_pos (by linarith) hden_pos
        have hhit_z : lsrHit X c A C g i z :=
          ⟨hi_not, hz_pos, -1, by norm_num, hden_pos.ne', rfl⟩
        have hγz : γ ≤ z := hmin i z hhit_z
        have hz_le : z ≤ C / a := by
          unfold z
          rw [div_le_div_iff₀ hden_pos ha_pos]
          have h2 : c i * a < C * α := by
            have := mul_lt_mul_of_pos_right hΔ ha_pos
            rw [mul_right_comm, div_mul_cancel₀ _ ha_pos.ne'] at this
            exact this
          linarith
        exact hγz.trans hz_le
  · exact hγ.le

private lemma lsrSegment_corr_bound {n m : ℕ} {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m}
    {k : ℕ} {γ : ℝ}
    (hC : 0 < P.C k) (hsup : lsrSup (lsrCC X y P k) (P.C k))
    (hAsub : P.A k ⊆ lsrActive (lsrCC X y P k) (P.C k))
    (hBA : P.B k = P.A k)
    (hface : lsrFace (lsrFlip X (lsrSigns (lsrCC X y P k))) (P.A k) (P.g k))
    (hnext : lsrNext X (lsrCC X y P k) (P.A k) (P.C k) (P.g k) γ)
    (hdrop : ∀ i ∈ lsrActive (lsrCC X y P k) (P.C k) \ P.A k,
      lsrGauge (P.A k) (P.g k) <
        lsrSign (lsrCC X y P k i) * lsrDot (X i) (lsrStepDir X (lsrCC X y P k) (P.A k) (P.g k)))
    {t : ℝ} (ht0 : 0 ≤ t) (htγ : t ≤ γ) :
    let c' := lsrCorr X (y - lsrFit X (rqB X y P k t))
    let C' := P.C k - t * lsrGauge (P.A k) (P.g k)
    0 ≤ C' ∧ lsrSup c' C' ∧ ∀ j ∈ P.A k, c' j = C' * lsrSign (lsrCC X y P k j) := by
  intro c' C'
  set c := lsrCC X y P k
  set a := lsrGauge (P.A k) (P.g k)
  have ha_pos : 0 < a := lsrGaugePos hface
  have hγ_le : γ ≤ P.C k / a := lsrGamma_le_div hC hsup hface hnext hdrop
  have hC'_nonneg : 0 ≤ C' := by
    have ht_le : t ≤ P.C k / a := htγ.trans hγ_le
    have hmul : t * a ≤ P.C k := (le_div_iff₀ ha_pos).mp ht_le
    linarith
  have hact_eq : ∀ j ∈ P.A k, c' j = C' * lsrSign (c j) := by
    intro j hj
    have hc'_j := lsrCorr_ray X y P k t j
    rw [hBA] at hc'_j
    have hdot := lsrActive_dot_stepDir hface hj
    have hcj : c j = P.C k * lsrSign (c j) :=
      lsrSign_mul_eq_self hC (mem_filter.mp (hAsub hj)).2
    have hcalc : c j - t * (lsrSign (c j) * a) = (P.C k - t * a) * lsrSign (c j) := by
      linarith [hcj]
    unfold c' C'
    rw [hc'_j, hdot]
    exact hcalc
  have hle : ∀ j, |c' j| ≤ C' := by
    intro j
    by_cases hj : j ∈ P.A k
    · rw [hact_eq j hj, abs_mul, abs_of_nonneg hC'_nonneg, lsrFaceSign' hface hj, mul_one]
    · have hsign_bound : ∀ s : ℝ, |s| = 1 → s * c' j ≤ C' := by
        intro s hs
        have hc'_j := lsrCorr_ray X y P k t j
        rw [hBA] at hc'_j
        set α := lsrDot (X j) (lsrStepDir X c (P.A k) (P.g k))
        have hrew : s * c' j ≤ C' ↔ t * (a - s * α) ≤ P.C k - s * c j := by
          unfold c' C'
          rw [hc'_j]
          change s * (c j - t * α) ≤ P.C k - t * a ↔ _
          constructor <;> intro h <;> linarith
        rw [hrew]
        have hscj : s * c j ≤ P.C k := by
          calc s * c j ≤ |s * c j| := le_abs_self _
            _ = |c j| := by rw [abs_mul, hs, one_mul]
            _ ≤ P.C k := hsup.1 j
        by_cases hnum : 0 < P.C k - s * c j
        · by_cases hden : 0 < a - s * α
          · set z := (P.C k - s * c j) / (a - s * α)
            have hz_pos : 0 < z := div_pos hnum hden
            have hhit : lsrHit X c (P.A k) (P.C k) (P.g k) j z :=
              ⟨hj, hz_pos, s, hs, hden.ne', rfl⟩
            have hγz : γ ≤ z := by
              rcases hnext with ⟨_, hmin⟩ | ⟨hno, _⟩
              · exact hmin j z hhit
              · exact False.elim (hno j z hhit)
            have htz : t ≤ z := htγ.trans hγz
            exact (le_div_iff₀ hden).mp htz
          · push Not at hden
            have : t * (a - s * α) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hden
            linarith
        · have heq : s * c j = P.C k := by linarith
          have hcj_abs : |c j| = P.C k := by
            apply le_antisymm (hsup.1 j)
            calc P.C k = s * c j := heq.symm
              _ ≤ |s * c j| := le_abs_self _
              _ = |c j| := by rw [abs_mul, hs, one_mul]
          have hs_eq : s = lsrSign (c j) := by
            rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
            · have hp : 0 < c j := by linarith
              simp [lsrSign, hp, not_lt.mpr hp.le]
            · have hn : c j < 0 := by linarith
              simp [lsrSign, hn]
          have hj_mem : j ∈ lsrActive c (P.C k) \ P.A k :=
            mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ j, hcj_abs⟩, hj⟩
          have hgt : a < s * α := by rw [hs_eq]; exact hdrop j hj_mem
          have hmul : t * (a - s * α) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (by linarith)
          linarith
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h := hsign_bound (-1) (by norm_num); linarith
      · have h := hsign_bound 1 (by norm_num); linarith
  obtain ⟨j0, hj0⟩ := hface.ne
  refine ⟨hC'_nonneg, ⟨hle, ⟨j0, ?_⟩⟩, hact_eq⟩
  rw [hact_eq j0 hj0, abs_mul, abs_of_nonneg hC'_nonneg, lsrFaceSign' hface hj0, mul_one]

private lemma lsrNo_sign_flip {n m : ℕ} {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m}
    {k : ℕ} (htran : lsrTransition lsrMode.lasso X y P k)
    {t : ℝ} (ht0 : 0 ≤ t) (htk : t ≤ P.t k) (j : Fin m) :
    0 ≤ P.b k j * rqB X y P k t j := by
  set d := lsrDrift X y P k
  have hval : rqB X y P k t j = P.b k j + t * d j := rfl
  rw [hval]
  by_cases hbj : P.b k j = 0
  · simp [hbj]
  · by_cases hdj : d j = 0
    · rw [hdj, mul_zero, add_zero]
      exact mul_self_nonneg _
    · by_cases hprod : 0 ≤ P.b k j * d j
      · have : P.b k j * (P.b k j + t * d j) = P.b k j * P.b k j + t * (P.b k j * d j) := by ring
        rw [this]
        exact add_nonneg (mul_self_nonneg _) (mul_nonneg ht0 hprod)
      · push Not at hprod
        set u := lsrBreak (P.b k) d j
        have hu_pos : 0 < u := by
          unfold u lsrBreak
          have hsq : 0 < d j * d j := mul_self_pos.mpr hdj
          have h1 : 0 < (-P.b k j) * d j := by linarith
          have h2 : -P.b k j / d j = ((-P.b k j) * d j) / (d j * d j) := by field_simp [hdj]
          rw [h2]
          exact div_pos h1 hsq
        have hcross : lsrCross (P.b k) d j u := ⟨hdj, rfl, hu_pos⟩
        have htk_le : P.t k ≤ u := by
          obtain ⟨_, _, γ, _, hbr⟩ := htran
          rcases hbr with ⟨htγ, hle, _⟩ | ⟨_, _, _, hfirst, _⟩
          · rw [htγ]; exact hle rfl j u hcross
          · exact hfirst.2 j u hcross
        have htu : t ≤ u := htk.trans htk_le
        have h1 : t * (P.b k j * d j) ≥ u * (P.b k j * d j) :=
          mul_le_mul_of_nonpos_right htu hprod.le
        have h2 : u * (P.b k j * d j) = -(P.b k j * P.b k j) := by
          unfold u lsrBreak
          field_simp [hdj]
        linarith

private lemma lsrActive_at_strict_step {n m : ℕ} {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m}
    {k : ℕ} {γ : ℝ}
    (hC : 0 < P.C k) (hsup : lsrSup (lsrCC X y P k) (P.C k))
    (hAsub : P.A k ⊆ lsrActive (lsrCC X y P k) (P.C k))
    (hBA : P.B k = P.A k)
    (hface : lsrFace (lsrFlip X (lsrSigns (lsrCC X y P k))) (P.A k) (P.g k))
    (hnext : lsrNext X (lsrCC X y P k) (P.A k) (P.C k) (P.g k) γ)
    (hdrop : ∀ i ∈ lsrActive (lsrCC X y P k) (P.C k) \ P.A k,
      lsrGauge (P.A k) (P.g k) <
        lsrSign (lsrCC X y P k i) * lsrDot (X i) (lsrStepDir X (lsrCC X y P k) (P.A k) (P.g k)))
    (hb_next : P.b (k + 1) = rqB X y P k (P.t k))
    (ht_pos : 0 < P.t k) (ht_lt : P.t k < γ)
    (hC1_eq : P.C (k + 1) = P.C k - P.t k * lsrGauge (P.A k) (P.g k))
    (hC1_pos : 0 < P.C (k + 1)) :
    lsrActive (lsrCC X y P (k + 1)) (P.C (k + 1)) = P.A k := by
  set c := lsrCC X y P k
  set a := lsrGauge (P.A k) (P.g k)
  have hseg := lsrSegment_corr_bound hC hsup hAsub hBA hface hnext hdrop ht_pos.le ht_lt.le
  ext i
  simp only [lsrActive, mem_filter, mem_univ, true_and]
  constructor
  · intro hi_eq
    by_contra hi_not
    set c1 := lsrCC X y P (k + 1) i
    have hne : c1 ≠ 0 := abs_pos.mp (hi_eq.symm ▸ hC1_pos)
    set s := lsrSign c1
    have hs : |s| = 1 := lsrSign_abs_eq_one hne
    have hsc1 : s * c1 = P.C (k + 1) := (rrSignDot c1).trans hi_eq
    have hc1_eq : c1 = c i - P.t k * lsrDot (X i) (lsrStepDir X c (P.A k) (P.g k)) := by
      unfold c1 lsrCC
      rw [hb_next]
      have h := lsrCorr_ray X y P k (P.t k) i
      rwa [hBA] at h
    set α := lsrDot (X i) (lsrStepDir X c (P.A k) (P.g k))
    have hbal : P.t k * (a - s * α) = P.C k - s * c i := by
      rw [hC1_eq, hc1_eq] at hsc1
      linarith
    have hscj : s * c i ≤ P.C k := by
      calc s * c i ≤ |s * c i| := le_abs_self _
        _ = |c i| := by rw [abs_mul, hs, one_mul]
        _ ≤ P.C k := hsup.1 i
    by_cases hnum : 0 < P.C k - s * c i
    · have hden_pos : 0 < a - s * α := pos_of_mul_pos_right (hbal.symm ▸ hnum) ht_pos.le
      have hhit : lsrHit X c (P.A k) (P.C k) (P.g k) i (P.t k) :=
        ⟨hi_not, ht_pos, s, hs, hden_pos.ne', (eq_div_iff hden_pos.ne').mpr hbal⟩
      have hγle : γ ≤ P.t k := by
        rcases hnext with ⟨_, hmin⟩ | ⟨hno, _⟩
        · exact hmin i (P.t k) hhit
        · exact False.elim (hno i (P.t k) hhit)
      linarith
    · have heq : s * c i = P.C k := by linarith
      have hci_abs : |c i| = P.C k := by
        apply le_antisymm (hsup.1 i)
        calc P.C k = s * c i := heq.symm
          _ ≤ |s * c i| := le_abs_self _
          _ = |c i| := by rw [abs_mul, hs, one_mul]
      have hs_eq : s = lsrSign (c i) := by
        rcases eq_or_eq_neg_of_abs_eq hs with h1 | h1
        · have hp : 0 < c i := by rw [h1, one_mul] at heq; linarith
          rw [h1]; simp [lsrSign, hp, not_lt.mpr hp.le]
        · have hn : c i < 0 := by rw [h1] at heq; linarith
          rw [h1]; simp [lsrSign, hn]
      have hi_mem : i ∈ lsrActive c (P.C k) \ P.A k :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ i, hci_abs⟩, hi_not⟩
      have hgt : a < s * α := by rw [hs_eq]; exact hdrop i hi_mem
      have hneg : P.t k * (a - s * α) < 0 := mul_neg_of_pos_of_neg ht_pos (by linarith)
      linarith
  · intro hiA
    have h1 := hseg.2.2 i hiA
    change lsrCorr X (y - lsrFit X (rqB X y P k (P.t k))) i = _ at h1
    unfold lsrCC
    rw [hb_next, h1, ← hC1_eq, abs_mul, abs_of_nonneg hC1_pos.le, lsrFaceSign' hface hiA, mul_one]

-- ============================================================
-- Part 3: Proving `rqBreaks` from `lsrRun lsrMode.lasso` + `rqSingle`
-- ============================================================

private def StepInv {n m : ℕ} (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m) (k : ℕ) : Prop :=
  (∀ j, j ∉ P.A k → P.b k j = 0) ∧
  (∀ j, lsrCC X y P k j * P.b k j = P.C k * |P.b k j|) ∧
  (∀ j ∈ P.A k, P.b k j = 0 → 0 < lsrW (P.A k) (P.g k) j) ∧
  (∀ i ∈ lsrActive (lsrCC X y P k) (P.C k) \ P.A k,
    lsrGauge (P.A k) (P.g k) <
      lsrSign (lsrCC X y P k i) * lsrDot (X i) (lsrStepDir X (lsrCC X y P k) (P.A k) (P.g k)))

private lemma stepInv_zero {n m : ℕ} {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m}
    (hx : lsrDesign X) (hrun : lsrRun lsrMode.lasso X y P) (hsingle : rqSingle X y P)
    (h0 : 0 < P.L) : StepInv X y P 0 := by
  have hb0 : P.b 0 = 0 := hrun.1.1
  have hch0 := (hrun.1.2.2 0 h0).1
  have hBA0 : P.B 0 = P.A 0 := by simpa using hch0.2.2.2.2
  have hface0 : lsrFace (lsrFlip X (lsrSigns (lsrCC X y P 0))) (P.A 0) (P.g 0) := by
    rw [← hBA0]; exact hch0.2.2.2.1
  obtain ⟨M, hMsup, hA0M⟩ := hrun.1.2.1
  have hMC : M = P.C 0 := lsrSupUnique hMsup hch0.2.1
  have hA0_eq : P.A 0 = lsrActive (lsrCC X y P 0) (P.C 0) := by rw [hA0M, hMC]
  refine ⟨fun j _ => by simp [hb0], fun j => by simp [hb0], ?_, ?_⟩
  · intro j hj _
    have hsupp0 : lsrSupport (P.b 0) = ∅ := by
      ext i; simp [lsrSupport, hb0]
    have hcard1 : (P.A 0).card = 1 := by
      have h := hsingle.1 0 h0
      rw [← hA0_eq, hsupp0, sdiff_empty] at h
      exact h
    obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hcard1
    have hjj : j = j0 := by rw [hj0, mem_singleton] at hj; exact hj
    subst hjj
    have hgram := hface0.gram j (by rw [hj0]; exact mem_singleton_self j)
    have hmix0 : lsrMix (lsrFlip X (lsrSigns (lsrCC X y P 0))) {j} (P.g 0) =
        lsrScale (P.g 0 j) (lsrFlip X (lsrSigns (lsrCC X y P 0)) j) := by
      funext i; unfold lsrMix lsrScale; rw [sum_singleton]
    rw [hj0, hmix0, lsrDotScaleR] at hgram
    change P.g 0 j * lsrLoss (lsrFlip X (lsrSigns (lsrCC X y P 0)) j) = 1 at hgram
    rw [lsrFaceUnit hx hface0 (by rw [hj0]; exact mem_singleton_self j), mul_one] at hgram
    have hg_pos : 0 < P.g 0 j := by linarith
    exact mul_pos (lsrGaugePos hface0) hg_pos
  · intro i hi
    rw [← hA0_eq, sdiff_self] at hi
    exact False.elim (notMem_empty _ hi)

private lemma stepInv_succ {n m : ℕ} {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m}
    (hx : lsrDesign X) (hrun : lsrRun lsrMode.lasso X y P) (hsingle : rqSingle X y P)
    {k : ℕ} (hk1 : k + 1 < P.L) (ih : StepInv X y P k) :
    StepInv X y P (k + 1) := by
  have hk : k < P.L := Nat.lt_of_succ_lt hk1
  obtain ⟨hch, htran⟩ := hrun.1.2.2 k hk
  obtain ⟨hch1, _⟩ := hrun.1.2.2 (k + 1) hk1
  have hBA : P.B k = P.A k := by simpa using hch.2.2.2.2
  have hBA1 : P.B (k + 1) = P.A (k + 1) := by simpa using hch1.2.2.2.2
  have hface : lsrFace (lsrFlip X (lsrSigns (lsrCC X y P k))) (P.A k) (P.g k) := by
    rw [← hBA]; exact hch.2.2.2.1
  have hface1 : lsrFace (lsrFlip X (lsrSigns (lsrCC X y P (k + 1)))) (P.A (k + 1)) (P.g (k + 1)) := by
    rw [← hBA1]; exact hch1.2.2.2.1
  have ⟨ht_pos, hb_next, γ, hnext_B, hbr⟩ := htran
  have hnext : lsrNext X (lsrCC X y P k) (P.A k) (P.C k) (P.g k) γ := by rwa [← hBA]
  have ht_le_γ : P.t k ≤ γ := by
    rcases hbr with ⟨h1, _⟩ | ⟨_, h2, _⟩
    · exact h1.le
    · exact h2.le
  have hseg := lsrSegment_corr_bound hch.1 hch.2.1 hch.2.2.1 hBA hface hnext ih.2.2.2 ht_pos.le ht_le_γ
  have hC1_eq : P.C (k + 1) = P.C k - P.t k * lsrGauge (P.A k) (P.g k) := by
    have hsup1 : lsrSup (lsrCC X y P (k + 1)) (P.C (k + 1)) := hch1.2.1
    have hsup2 : lsrSup (lsrCC X y P (k + 1)) (P.C k - P.t k * lsrGauge (P.A k) (P.g k)) := by
      unfold lsrCC; rw [hb_next]; exact hseg.2.1
    exact lsrSupUnique hsup1 hsup2
  have hact1_eq : ∀ j ∈ P.A k, lsrCC X y P (k + 1) j = P.C (k + 1) * lsrSign (lsrCC X y P k j) := by
    intro j hj
    unfold lsrCC; rw [hb_next, hC1_eq]; exact hseg.2.2 j hj
  have hsign_same : ∀ j ∈ P.A k, lsrSign (lsrCC X y P (k + 1) j) = lsrSign (lsrCC X y P k j) := by
    intro j hj
    exact lsrSign_eq_of_eq_mul_pos hch1.1 (lsrFaceSign hface hj) (hact1_eq j hj)
  have hA_sub_act1 : P.A k ⊆ lsrActive (lsrCC X y P (k + 1)) (P.C (k + 1)) := by
    intro j hj
    refine mem_filter.mpr ⟨mem_univ j, ?_⟩
    rw [hact1_eq j hj, abs_mul, abs_of_nonneg hch1.1.le, lsrFaceSign' hface hj, mul_one]
  -- Prove I2(k+1): c_{k+1} j * b_{k+1} j = C_{k+1} * |b_{k+1} j| for all j
  have hI2 : ∀ j, lsrCC X y P (k + 1) j * P.b (k + 1) j = P.C (k + 1) * |P.b (k + 1) j| := by
    intro j
    by_cases hj : j ∈ P.A k
    · have hsign_b : lsrSign (lsrCC X y P k j) * P.b (k + 1) j = |P.b (k + 1) j| := by
        by_cases hbj : P.b k j = 0
        · have hw_pos : 0 < lsrW (P.A k) (P.g k) j := ih.2.2.1 j hj hbj
          have hp := mul_nonneg ht_pos.le hw_pos.le
          have hval : P.b (k + 1) j = lsrSign (lsrCC X y P k j) * (P.t k * lsrW (P.A k) (P.g k) j) := by
            rw [hb_next]
            simp only [lsrRay, Pi.add_apply, lsrScale, hbj, zero_add, lsrDrift, lsrD, hBA,
              hj, ↓reduceIte, lsrSigns]
            ring
          rw [hval]
          have hne : lsrCC X y P k j ≠ 0 :=
            abs_pos.mp ((mem_filter.mp (hch.2.2.1 hj)).2.symm ▸ hch.1)
          rw [← mul_assoc, lsrSign_sq_eq_one hne, one_mul, abs_mul, lsrSign_abs_eq_one hne,
            one_mul, abs_of_nonneg hp]
        · have hnoflip := lsrNo_sign_flip htran ht_pos.le le_rfl j
          change 0 ≤ P.b k j * lsrRay (P.b k) (P.t k) (lsrDrift X y P k) j at hnoflip
          rw [← hb_next] at hnoflip
          refine rqMatch (lsrSign (lsrCC X y P k j)) (P.b k j) (P.b (k + 1) j) ?_ hbj hnoflip
          have hck := lsrSign_mul_eq_self hch.1 (mem_filter.mp (hch.2.2.1 hj)).2
          have h1 := ih.2.1 j
          rw [hck, mul_assoc] at h1
          exact mul_left_cancel₀ hch.1.ne' h1
      rw [hact1_eq j hj, mul_assoc, hsign_b]
    · have hb1j : P.b (k + 1) j = 0 := by
        rw [hb_next]
        simp [lsrRay, lsrScale, ih.1 j hj, lsrDrift, lsrD, hBA, hj]
      rw [hb1j]; simp
  -- Split on the two transition branches (Addition vs Lasso Drop)
  rcases hbr with ⟨htγ, _, M, hMsup, hA1_eqM⟩ | ⟨_, ht_lt, j_drop, hfirst, hA1_erase⟩
  · -- BRANCH 1: Addition step (P.t k = γ, P.A (k+1) = lsrActive c_{k+1} C_{k+1})
    have hMC : M = P.C (k + 1) := lsrSupUnique hMsup hch1.2.1
    have hA1_eq : P.A (k + 1) = lsrActive (lsrCC X y P (k + 1)) (P.C (k + 1)) := by
      rw [hA1_eqM, hMC]
    have hA_sub : P.A k ⊆ P.A (k + 1) := hA1_eq ▸ hA_sub_act1
    have hI1 : ∀ j, j ∉ P.A (k + 1) → P.b (k + 1) j = 0 := by
      intro j hj
      have hjA : j ∉ P.A k := fun h => hj (hA_sub h)
      rw [hb_next]
      simp [lsrRay, lsrScale, ih.1 j hjA, lsrDrift, lsrD, hBA, hjA]
    have hI4 : ∀ i ∈ lsrActive (lsrCC X y P (k + 1)) (P.C (k + 1)) \ P.A (k + 1),
        lsrGauge (P.A (k + 1)) (P.g (k + 1)) <
          lsrSign (lsrCC X y P (k + 1) i) *
            lsrDot (X i) (lsrStepDir X (lsrCC X y P (k + 1)) (P.A (k + 1)) (P.g (k + 1))) := by
      intro i hi
      rw [← hA1_eq, sdiff_self] at hi
      exact False.elim (notMem_empty _ hi)
    -- Extract the unique entering variable j_new and prove no variable crossed 0
    have hsing3 := hsingle.2.2 k hk1
    have hdiff_empty : P.A k \ P.A (k + 1) = ∅ := sdiff_eq_empty_iff_subset.mpr hA_sub
    have hadd_card : (P.A (k + 1) \ P.A k).card = 1 := by
      have h := hsing3.2
      rw [hdiff_empty, empty_union] at h
      exact h
    obtain ⟨j_new, hj_new_eq⟩ := Finset.card_eq_one.mp hadd_card
    have hj_new_mem : j_new ∈ P.A (k + 1) \ P.A k := by
      rw [hj_new_eq]; exact mem_singleton_self j_new
    have hj_new_in : j_new ∈ P.A (k + 1) := (mem_sdiff.mp hj_new_mem).1
    have hj_new_not : j_new ∉ P.A k := (mem_sdiff.mp hj_new_mem).2
    have hA1_ins : P.A (k + 1) = insert j_new (P.A k) := by
      ext j
      rw [mem_insert]
      constructor
      · intro hj
        by_cases hjA : j ∈ P.A k
        · exact Or.inr hjA
        · have : j ∈ P.A (k + 1) \ P.A k := mem_sdiff.mpr ⟨hj, hjA⟩
          rw [hj_new_eq, mem_singleton] at this
          exact Or.inl this
      · rintro (rfl | hjA)
        · exact hj_new_in
        · exact hA_sub hjA
    have hno_cross : ∀ i ∈ P.A k, ¬ lsrCross (P.b k) (lsrDrift X y P k) i (P.t k) := by
      intro i hiA hci
      have hE1 : ((P.A (k + 1) \ P.A k) ∪
          univ.filter (fun j => lsrCross (P.b k) (lsrDrift X y P k) j (P.t k))).card = 1 :=
        hsing3.1
      have hsub_E : {j_new, i} ⊆ (P.A (k + 1) \ P.A k) ∪
          univ.filter (fun j => lsrCross (P.b k) (lsrDrift X y P k) j (P.t k)) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact mem_union_left _ hj_new_mem
        · rw [hx]; exact mem_union_right _ (mem_filter.mpr ⟨mem_univ i, hci⟩)
      have hne_ji : j_new ≠ i := fun h => hj_new_not (h ▸ hiA)
      have h2 : 2 ≤ ((P.A (k + 1) \ P.A k) ∪
          univ.filter (fun j => lsrCross (P.b k) (lsrDrift X y P k) j (P.t k))).card := by
        calc 2 = ({j_new, i} : Finset (Fin m)).card := (Finset.card_pair hne_ji).symm
          _ ≤ _ := Finset.card_le_card hsub_E
      omega
    have hI3 : ∀ j ∈ P.A (k + 1), P.b (k + 1) j = 0 → 0 < lsrW (P.A (k + 1)) (P.g (k + 1)) j := by
      intro j hj hbj1
      rw [hA1_ins, mem_insert] at hj
      rcases hj with hjj | hjA
      · rw [hjj]
        -- j = j_new: apply rrGramEnter!
        let Y := lsrFlip X (lsrSigns (lsrCC X y P (k + 1)))
        let Z := lsrFlip X (lsrSigns (lsrCC X y P k))
        have hYZ : ∀ i ∈ P.A k, Z i = Y i := by
          intro i hi; unfold Z Y lsrFlip lsrSigns; rw [hsign_same i hi]
        have hmix : lsrMix Z (P.A k) (P.g k) = lsrMix Y (P.A k) (P.g k) := by
          funext r; exact sum_congr rfl fun i hi => by rw [hYZ i hi]
        have hface_ins : lsrFace Y (insert j_new (P.A k)) (P.g (k + 1)) := by
          rw [← hA1_ins]; exact hface1
        have hp_gram : ∀ i ∈ P.A k, lsrDot (Y i) (lsrMix Y (P.A k) (P.g k)) = 1 := by
          intro i hi; rw [← hmix, ← hYZ i hi]; exact hface.gram i hi
        -- Show lsrDot (Y j_new) (lsrMix Y (P.A k) (P.g k)) < 1
        set s_new := lsrSign (lsrCC X y P (k + 1) j_new)
        have hs_abs : |s_new| = 1 := lsrFaceSign hface1 hj_new_in
        have hs_c1 : s_new * lsrCC X y P (k + 1) j_new = P.C (k + 1) :=
          (rrSignDot _).trans (mem_filter.mp (hch1.2.2.1 hj_new_in)).2
        have hray_new : lsrCC X y P (k + 1) j_new =
            lsrCC X y P k j_new -
              P.t k * (lsrGauge (P.A k) (P.g k) * lsrDot (X j_new) (lsrMix Y (P.A k) (P.g k))) := by
          have h1 := lsrCorr_ray X y P k (P.t k) j_new
          rw [hBA] at h1
          have hstep : lsrStepDir X (lsrCC X y P k) (P.A k) (P.g k) =
              lsrScale (lsrGauge (P.A k) (P.g k)) (lsrMix Y (P.A k) (P.g k)) := by
            unfold lsrStepDir lsrDir lsrW
            rw [lsrMixScale, ← hmix]
          unfold lsrCC; rw [hb_next]
          change lsrCorr X (y - lsrFit X (rqB X y P k (P.t k))) j_new = _
          rw [h1, hstep, lsrDotScaleR]
          rfl
        -- Show s_new * c_k j_new < P.C k (even if |c_k j_new| = P.C k, using ih.2.2.2!)
        have hstrict : s_new * lsrCC X y P k j_new < P.C k := by
          have hle_ck : s_new * lsrCC X y P k j_new ≤ P.C k := by
            calc s_new * lsrCC X y P k j_new ≤ |s_new * lsrCC X y P k j_new| := le_abs_self _
              _ = |lsrCC X y P k j_new| := by rw [abs_mul, hs_abs, one_mul]
              _ ≤ P.C k := hch.2.1.1 j_new
          apply lt_of_le_of_ne hle_ck
          intro heq
          have hcj_abs : |lsrCC X y P k j_new| = P.C k := by
            apply le_antisymm (hch.2.1.1 j_new)
            calc P.C k = s_new * lsrCC X y P k j_new := heq.symm
              _ ≤ |s_new * lsrCC X y P k j_new| := le_abs_self _
              _ = |lsrCC X y P k j_new| := by rw [abs_mul, hs_abs, one_mul]
          have hs_eq : s_new = lsrSign (lsrCC X y P k j_new) := by
            rcases eq_or_eq_neg_of_abs_eq hs_abs with h1 | h1
            · have hp : 0 < lsrCC X y P k j_new := by rw [h1, one_mul] at heq; linarith [hch.1]
              rw [h1]; simp [lsrSign, hp, not_lt.mpr hp.le]
            · have hn : lsrCC X y P k j_new < 0 := by rw [h1] at heq; linarith [hch.1]
              rw [h1]; simp [lsrSign, hn]
          have hmem_sdiff : j_new ∈ lsrActive (lsrCC X y P k) (P.C k) \ P.A k :=
            mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ j_new, hcj_abs⟩, hj_new_not⟩
          have hgt := ih.2.2.2 j_new hmem_sdiff
          have hstep : lsrStepDir X (lsrCC X y P k) (P.A k) (P.g k) =
              lsrScale (lsrGauge (P.A k) (P.g k)) (lsrMix Y (P.A k) (P.g k)) := by
            unfold lsrStepDir lsrDir lsrW; rw [lsrMixScale, ← hmix]
          rw [hstep, lsrDotScaleR, ← hs_eq] at hgt
          rw [hray_new, hC1_eq] at hs_c1
          nlinarith
        have hdot_lt : lsrDot (Y j_new) (lsrMix Y (P.A k) (P.g k)) < 1 := by
          change lsrDot (lsrScale s_new (X j_new)) (lsrMix Y (P.A k) (P.g k)) < 1
          rw [lsrDotScale]
          rw [hray_new, hC1_eq] at hs_c1
          have hta_pos : 0 < P.t k * lsrGauge (P.A k) (P.g k) :=
            mul_pos ht_pos (lsrGaugePos hface)
          nlinarith
        have hg_pos : 0 < P.g (k + 1) j_new :=
          rrGramEnter hj_new_not hface_ins hp_gram hdot_lt
        exact mul_pos (lsrGaugePos hface1) hg_pos
      · -- j ∈ P.A k: impossible that P.b (k+1) j = 0
        exfalso
        by_cases hbj0 : P.b k j = 0
        · have hw_pos : 0 < lsrW (P.A k) (P.g k) j := ih.2.2.1 j hjA hbj0
          have hne_s : lsrSign (lsrCC X y P k j) ≠ 0 := by
            have h := lsrFaceSign' hface hjA; intro hz; rw [hz, abs_zero] at h; norm_num at h
          have hval : P.b (k + 1) j = P.t k * (lsrSign (lsrCC X y P k j) * lsrW (P.A k) (P.g k) j) := by
            rw [hb_next]
            simp only [lsrRay, Pi.add_apply, lsrScale, hbj0, zero_add, lsrDrift, lsrD, hBA,
              hjA, ↓reduceIte, lsrSigns]
          rw [hval] at hbj1
          have hprod_ne : P.t k * (lsrSign (lsrCC X y P k j) * lsrW (P.A k) (P.g k) j) ≠ 0 :=
            mul_ne_zero ht_pos.ne' (mul_ne_zero hne_s hw_pos.ne')
          exact hprod_ne hbj1
        · have hval : P.b (k + 1) j = P.b k j + P.t k * lsrDrift X y P k j := by
            rw [hb_next]; rfl
          rw [hval] at hbj1
          have hdj : lsrDrift X y P k j ≠ 0 := by
            intro hz; rw [hz, mul_zero, add_zero] at hbj1; exact hbj0 hbj1
          have hbrk : P.t k = lsrBreak (P.b k) (lsrDrift X y P k) j := by
            unfold lsrBreak
            exact (eq_div_iff hdj).mpr (by linarith)
          exact hno_cross j hjA ⟨hdj, hbrk, ht_pos⟩
    exact ⟨hI1, hI2, hI3, hI4⟩
  · -- BRANCH 2: Lasso Drop step (P.t k < γ, j_drop crosses 0, P.A (k+1) = (P.A k).erase j_drop)
    have hdj_ne : lsrDrift X y P k j_drop ≠ 0 := hfirst.1.1
    have hj_in_A : j_drop ∈ P.A k := by
      by_contra hnot
      apply hdj_ne
      simp [lsrDrift, lsrD, hBA, hnot]
    have hbj_drop_zero : P.b (k + 1) j_drop = 0 := by
      have h1 : P.b (k + 1) j_drop = P.b k j_drop + P.t k * lsrDrift X y P k j_drop := by
        rw [hb_next]; rfl
      rw [h1, hfirst.1.2.1]
      unfold lsrBreak
      rw [div_mul_cancel₀ _ hdj_ne]
      ring
    have hI1 : ∀ j, j ∉ P.A (k + 1) → P.b (k + 1) j = 0 := by
      intro j hj
      rw [hA1_erase, mem_erase] at hj
      by_cases hjeq : j = j_drop
      · subst hjeq; exact hbj_drop_zero
      · have hjA : j ∉ P.A k := fun h => hj ⟨hjeq, h⟩
        rw [hb_next]
        simp [lsrRay, lsrScale, ih.1 j hjA, lsrDrift, lsrD, hBA, hjA]
    have hact1_eq_A : lsrActive (lsrCC X y P (k + 1)) (P.C (k + 1)) = P.A k :=
      lsrActive_at_strict_step hch.1 hch.2.1 hch.2.2.1 hBA hface hnext ih.2.2.2 hb_next
        ht_pos ht_lt hC1_eq hch1.1
    have hI3 : ∀ j ∈ P.A (k + 1), P.b (k + 1) j = 0 → 0 < lsrW (P.A (k + 1)) (P.g (k + 1)) j := by
      intro j hj hbj1
      exfalso
      have hcard1 : (P.A k \ lsrSupport (P.b (k + 1))).card = 1 := by
        have h := hsingle.1 (k + 1) hk1
        rwa [hact1_eq_A] at h
      have hj_ne : j ≠ j_drop := (mem_erase.mp (hA1_erase ▸ hj)).1
      have hjA : j ∈ P.A k := (mem_erase.mp (hA1_erase ▸ hj)).2
      have hsub2 : {j, j_drop} ⊆ P.A k \ lsrSupport (P.b (k + 1)) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_sdiff.mpr ⟨hjA, by simp [lsrSupport, hbj1]⟩
        · exact mem_sdiff.mpr ⟨hj_in_A, by simp [lsrSupport, hbj_drop_zero]⟩
      have h2 : 2 ≤ (P.A k \ lsrSupport (P.b (k + 1))).card := by
        calc 2 = ({j, j_drop} : Finset (Fin m)).card := (Finset.card_pair hj_ne).symm
          _ ≤ _ := Finset.card_le_card hsub2
      omega
    have hI4 : ∀ i ∈ lsrActive (lsrCC X y P (k + 1)) (P.C (k + 1)) \ P.A (k + 1),
        lsrGauge (P.A (k + 1)) (P.g (k + 1)) <
          lsrSign (lsrCC X y P (k + 1) i) *
            lsrDot (X i) (lsrStepDir X (lsrCC X y P (k + 1)) (P.A (k + 1)) (P.g (k + 1))) := by
      intro i hi
      rw [hact1_eq_A, hA1_erase] at hi
      have hi_eq : i = j_drop := by
        have h1 := mem_sdiff.mp hi
        by_contra hne
        exact h1.2 (mem_erase.mpr ⟨hne, h1.1⟩)
      rw [hi_eq]
      -- Show P.g k j_drop < 0
      have hbk_ne : P.b k j_drop ≠ 0 := by
        intro hz
        have h2 := hfirst.1.2.1
        unfold lsrBreak at h2
        rw [hz, neg_zero, zero_div] at h2
        linarith
      have hprod_neg : P.b k j_drop * lsrDrift X y P k j_drop < 0 := by
        have h2 := hfirst.1.2.1
        unfold lsrBreak at h2
        have hsq : 0 < lsrDrift X y P k j_drop * lsrDrift X y P k j_drop :=
          mul_self_pos.mpr hdj_ne
        have h3 : P.t k * (lsrDrift X y P k j_drop * lsrDrift X y P k j_drop) =
            -(P.b k j_drop * lsrDrift X y P k j_drop) := by
          rw [h2]; field_simp [hdj_ne]
        nlinarith
      have hs_bk : lsrSign (lsrCC X y P k j_drop) * P.b k j_drop = |P.b k j_drop| := by
        have hck := lsrSign_mul_eq_self hch.1 (mem_filter.mp (hch.2.2.1 hj_in_A)).2
        have h1 := ih.2.1 j_drop
        rw [hck, mul_assoc] at h1
        exact mul_left_cancel₀ hch.1.ne' h1
      have hd_eq : lsrDrift X y P k j_drop =
          lsrSign (lsrCC X y P k j_drop) * (lsrGauge (P.A k) (P.g k) * P.g k j_drop) := by
        simp only [lsrDrift, lsrD, hBA, hj_in_A, ↓reduceIte, lsrSigns, lsrW, lsrScale]
      have hg_neg : P.g k j_drop < 0 := by
        rw [hd_eq] at hprod_neg
        have hrew : P.b k j_drop *
            (lsrSign (lsrCC X y P k j_drop) * (lsrGauge (P.A k) (P.g k) * P.g k j_drop)) =
            |P.b k j_drop| * lsrGauge (P.A k) (P.g k) * P.g k j_drop := by
          rw [← hs_bk]; ring
        rw [hrew] at hprod_neg
        have hpos_coeff : 0 < |P.b k j_drop| * lsrGauge (P.A k) (P.g k) :=
          mul_pos (abs_pos.mpr hbk_ne) (lsrGaugePos hface)
        nlinarith
      -- Apply lsrDrop_gram_gt_one
      let Y := lsrFlip X (lsrSigns (lsrCC X y P (k + 1)))
      let Z := lsrFlip X (lsrSigns (lsrCC X y P k))
      have hYZ : ∀ l ∈ P.A k, Z l = Y l := by
        intro l hl; unfold Z Y lsrFlip lsrSigns; rw [hsign_same l hl]
      have hmix_q : lsrMix Z (P.A k) (P.g k) = lsrMix Y (P.A k) (P.g k) := by
        funext r; exact sum_congr rfl fun l hl => by rw [hYZ l hl]
      have hA_ins : insert j_drop (P.A (k + 1)) = P.A k := by
        rw [hA1_erase]; exact insert_erase hj_in_A
      have hface_q : lsrFace Y (insert j_drop (P.A (k + 1))) (P.g k) := by
        rw [hA_ins]
        exact ⟨hface.ne, fun l hl => by rw [← hmix_q, ← hYZ l hl]; exact hface.gram l hl⟩
      have hgt_one : 1 < lsrDot (Y j_drop) (lsrMix Y (P.A (k + 1)) (P.g (k + 1))) :=
        lsrDrop_gram_gt_one hx rfl (by rw [hA1_erase]; exact notMem_erase _ _)
          hface_q hface1.gram hg_neg
      have hstep1 : lsrStepDir X (lsrCC X y P (k + 1)) (P.A (k + 1)) (P.g (k + 1)) =
          lsrScale (lsrGauge (P.A (k + 1)) (P.g (k + 1)))
            (lsrMix Y (P.A (k + 1)) (P.g (k + 1))) := by
        unfold lsrStepDir lsrDir lsrW; rw [lsrMixScale]
      rw [hstep1, lsrDotScaleR]
      have hdot_eq : lsrSign (lsrCC X y P (k + 1) j_drop) *
          lsrDot (X j_drop) (lsrMix Y (P.A (k + 1)) (P.g (k + 1))) =
          lsrDot (Y j_drop) (lsrMix Y (P.A (k + 1)) (P.g (k + 1))) := by
        change _ = lsrDot (lsrScale (lsrSign (lsrCC X y P (k + 1) j_drop)) (X j_drop)) _
        rw [lsrDotScale]
      have ha1_pos : 0 < lsrGauge (P.A (k + 1)) (P.g (k + 1)) := lsrGaugePos hface1
      have hmul_eq : lsrSign (lsrCC X y P (k + 1) j_drop) *
          (lsrGauge (P.A (k + 1)) (P.g (k + 1)) *
            lsrDot (X j_drop) (lsrMix Y (P.A (k + 1)) (P.g (k + 1)))) =
          lsrGauge (P.A (k + 1)) (P.g (k + 1)) *
            lsrDot (Y j_drop) (lsrMix Y (P.A (k + 1)) (P.g (k + 1))) := by
        rw [← hdot_eq]; ring
      rw [hmul_eq]
      nlinarith
    exact ⟨hI1, hI2, hI3, hI4⟩

private lemma stepInv_all {n m : ℕ} {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m}
    (hx : lsrDesign X) (hrun : lsrRun lsrMode.lasso X y P) (hsingle : rqSingle X y P) :
    ∀ k, k < P.L → StepInv X y P k := by
  intro k
  induction k with
  | zero => exact stepInv_zero hx hrun hsingle
  | succ k ih =>
    intro hk1
    exact stepInv_succ hx hrun hsingle hk1 (ih (Nat.lt_of_succ_lt hk1))

private lemma rqBreaks_of_lasso_single {n m : ℕ} {X : lsrX n m} {y : lsrV n} {P : lsrTrack n m}
    (hx : lsrDesign X) (hrun : lsrRun lsrMode.lasso X y P) (hsingle : rqSingle X y P) :
    rqBreaks X y P := by
  have hinv := stepInv_all hx hrun hsingle
  have hrqRun : rqRun lsrMode.lasso X y P := by
    refine ⟨hrun, fun k hk => ⟨fun h => False.elim (h rfl), fun h => False.elim (by cases h), ?_⟩⟩
    obtain ⟨hch, htran⟩ := hrun.1.2.2 k hk
    have hBA : P.B k = P.A k := by simpa using hch.2.2.2.2
    have hface : lsrFace (lsrFlip X (lsrSigns (lsrCC X y P k))) (P.A k) (P.g k) := by
      rw [← hBA]; exact hch.2.2.2.1
    have ⟨ht_pos, _, γ, hnext_B, hbr⟩ := htran
    have hnext : lsrNext X (lsrCC X y P k) (P.A k) (P.C k) (P.g k) γ := by rwa [← hBA]
    have ht_le_γ : P.t k ≤ γ := by
      rcases hbr with ⟨h1, _⟩ | ⟨_, h2, _⟩
      · exact h1.le
      · exact h2.le
    have hseg := lsrSegment_corr_bound hch.1 hch.2.1 hch.2.2.1 hBA hface hnext
      (hinv k hk).2.2.2 ht_pos.le ht_le_γ
    rw [hBA]
    linarith [hseg.1]
  refine ⟨hrqRun, hsingle, fun k hk => ?_⟩
  obtain ⟨hI1, _, hI3, hI4⟩ := hinv k hk
  obtain ⟨hch, htran⟩ := hrun.1.2.2 k hk
  have hBA : P.B k = P.A k := by simpa using hch.2.2.2.2
  have hface : lsrFace (lsrFlip X (lsrSigns (lsrCC X y P k))) (P.A k) (P.g k) := by
    rw [← hBA]; exact hch.2.2.2.1
  have ⟨_, _, γ, hnext_B, hbr⟩ := htran
  have hnext : lsrNext X (lsrCC X y P k) (P.A k) (P.C k) (P.g k) γ := by rwa [← hBA]
  have ht_le_γ : P.t k ≤ γ := by
    rcases hbr with ⟨h1, _⟩ | ⟨_, h2, _⟩
    · exact h1.le
    · exact h2.le
  refine ⟨hI1, hI3, fun t ht => ?_⟩
  have hseg := lsrSegment_corr_bound hch.1 hch.2.1 hch.2.2.1 hBA hface hnext hI4
    ht.1 (ht.2.trans ht_le_γ)
  exact ⟨hseg.2.1, fun j hj => ⟨hseg.2.2 j hj, lsrNo_sign_flip htran ht.1 ht.2 j⟩⟩

-- ============================================================
-- Part 4: Lasso Uniqueness, IVT Coverage, and Final Proof
-- ============================================================

private lemma lsrLasso_unique {n m : ℕ} {X : lsrX n m} {y : lsrV n} {t : ℝ} {b1 b2 : lsrV m}
    (hx : lsrDesign X) (h1 : lsrLasso X y t b1) (h2 : lsrLasso X y t b2) :
    b1 = b2 := by
  let bm : lsrV m := lsrScale (1 / 2) (b1 + b2)
  have hbm_L : lsrL bm ≤ t := by
    unfold lsrL bm lsrScale
    simp only [Pi.add_apply]
    have hsum : ∑ j : Fin m, |(1 / 2 : ℝ) * (b1 j + b2 j)| ≤
        (1 / 2 : ℝ) * (lsrL b1 + lsrL b2) := by
      unfold lsrL
      rw [← sum_add_distrib, mul_sum]
      apply sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    linarith [h1.1, h2.1]
  have hfit_bm : lsrFit X bm = lsrScale (1 / 2) (lsrFit X b1 + lsrFit X b2) := by
    funext i
    unfold lsrFit lsrMix bm lsrScale
    simp only [Pi.add_apply]
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have hpara : lsrLoss (y - lsrFit X bm) +
      lsrLoss (lsrScale (1 / 2) (lsrFit X b1 - lsrFit X b2)) =
      (lsrLoss (y - lsrFit X b1) + lsrLoss (y - lsrFit X b2)) / 2 := by
    rw [hfit_bm]
    unfold lsrLoss lsrDot lsrScale
    rw [← sum_add_distrib, ← sum_add_distrib, sum_div]
    apply sum_congr rfl
    intro i _
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hle1 : lsrLoss (y - lsrFit X b1) ≤ lsrLoss (y - lsrFit X bm) := h1.2 bm hbm_L
  have heq_loss : lsrLoss (y - lsrFit X b1) = lsrLoss (y - lsrFit X b2) :=
    le_antisymm (h1.2 b2 h2.1) (h2.2 b1 h1.1)
  have hdiff_zero : lsrLoss (lsrScale (1 / 2) (lsrFit X b1 - lsrFit X b2)) = 0 := by
    linarith [lsrZero (lsrScale (1 / 2) (lsrFit X b1 - lsrFit X b2))]
  have hscale_zero : lsrScale (1 / 2) (lsrFit X b1 - lsrFit X b2) = 0 :=
    lsrLossZero _ hdiff_zero
  have hfit_eq : lsrFit X b1 = lsrFit X b2 := by
    funext i
    have hi := congrFun hscale_zero i
    change (1 / 2 : ℝ) * (lsrFit X b1 i - lsrFit X b2 i) = 0 at hi
    linarith
  funext j
  exact hx.2.2 univ b1 b2 hfit_eq j (mem_univ j)

private lemma lsrOLS_lasso {n m : ℕ} {X : lsrX n m} {y : lsrV n} {b : lsrV m} {t : ℝ}
    (hols : lsrOLS X y b) (ht : lsrL b ≤ t) : lsrLasso X y t b := by
  refine ⟨ht, fun p _ => ?_⟩
  let r := y - lsrFit X b
  let z := lsrFit X p - lsrFit X b
  have hdot : lsrDot r z = 0 := by
    rw [lsrDotComm]
    unfold z
    rw [lsrDotSubL, lsrFit, lsrDotMix, lsrFit, lsrDotMix]
    have h0 : ∀ j : Fin m, lsrDot (X j) r = 0 := hols
    rw [sum_eq_zero (fun j _ => mul_eq_zero_of_right _ (h0 j)),
        sum_eq_zero (fun j _ => mul_eq_zero_of_right _ (h0 j)), sub_self]
  have hsub : y - lsrFit X p = r - z := (sub_sub_sub_cancel_right _ _ _).symm
  rw [hsub, lsrLossEq r z, hdot]
  change lsrLoss r ≤ lsrLoss r - 2 * 0 + lsrLoss z
  linarith [lsrZero z]

private lemma exists_bracket_step {f : ℕ → ℝ} {L : ℕ} {t : ℝ}
    (h0 : f 0 ≤ t) (hL : t ≤ f L) :
    L = 0 ∨ ∃ k < L, f k ≤ t ∧ t ≤ f (k + 1) := by
  induction L with
  | zero => exact Or.inl rfl
  | succ L ih =>
    by_cases hmid : t ≤ f L
    · rcases ih hmid with rfl | ⟨k, hk, h1, h2⟩
      · exact Or.inr ⟨0, Nat.zero_lt_succ 0, h0, hL⟩
      · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · push Not at hmid
      exact Or.inr ⟨L, Nat.lt_succ_self L, hmid.le, hL⟩

theorem solution : Audit.A3651.claim_1 := by
  intro n m X y P hx _ hrun hsingle
  have hbreaks : rqBreaks X y P := rqBreaks_of_lasso_single hx hrun hsingle
  have hopt : ∀ b, lsrAlong X y P b → lsrLasso X y (lsrL b) b :=
    lateBreakPathOptimality hx.1 hbreaks
  refine ⟨?_, hopt⟩
  intro t ht b hb
  by_cases htop : lsrL (P.b P.L) ≤ t
  · have hols_lasso : lsrLasso X y t (P.b P.L) := lsrOLS_lasso hrun.2 htop
    exact Or.inl (lsrLasso_unique hx hb hols_lasso)
  · push Not at htop
    have hf0 : lsrL (P.b 0) ≤ t := by
      rw [hrun.1.1]
      simpa [lsrL] using ht
    rcases exists_bracket_step (f := fun k => lsrL (P.b k)) hf0 htop.le with hL0 | ⟨k, hk, hlo, hhi⟩
    · rw [hL0] at htop; linarith
    · have htran := (hrun.1.2.2 k hk).2
      have hcont : Continuous (fun s : ℝ => lsrL (rqB X y P k s)) := by
        unfold lsrL rqB lsrRay lsrScale
        fun_prop
      have hf_zero : lsrL (rqB X y P k 0) = lsrL (P.b k) := by
        congr 1; funext j; simp [rqB, lsrRay, lsrScale]
      have hf_end : lsrL (rqB X y P k (P.t k)) = lsrL (P.b (k + 1)) := by
        rw [htran.2.1]; rfl
      have hmem : t ∈ Set.Icc (lsrL (rqB X y P k 0)) (lsrL (rqB X y P k (P.t k))) := by
        rw [hf_zero, hf_end]; exact ⟨hlo, hhi⟩
      obtain ⟨s, hs_mem, hs_eq⟩ :=
        intermediate_value_Icc htran.1.le hcont.continuousOn hmem
      have halong : lsrAlong X y P (rqB X y P k s) := Or.inr ⟨k, hk, s, hs_mem, rfl⟩
      have hlasso_s : lsrLasso X y t (rqB X y P k s) := by
        rw [← hs_eq]; exact hopt _ halong
      have heq : b = rqB X y P k s := lsrLasso_unique hx hb hlasso_s
      rw [heq]
      exact halong

end Sub.S6335
