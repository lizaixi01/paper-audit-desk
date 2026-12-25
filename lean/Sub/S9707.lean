import Mathlib
import Audit.A4017

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9707

open Audit.A4017
open Finset

lemma w584_sign_sq {a : ℝ} (ha : a ≠ 0) : lsrSign a * lsrSign a = 1 := by
  unfold lsrSign
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · exact absurd (le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)) ha

lemma w584_corr_step {n m : ℕ} (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m)
    (k : ℕ) (hB : P.B k = P.A k)
    (hb : P.b (k + 1) = lsrRay (P.b k) (P.t k) (lsrDrift X y P k)) (j : Fin m) :
    lsrCC X y P (k + 1) j =
      lsrCC X y P k j -
        P.t k * lsrDot (X j) (lsrStepDir X (lsrCC X y P k) (P.A k) (P.g k)) := by
  have hfit : lsrFit X (P.b (k + 1)) =
      lsrRay (lsrFit X (P.b k)) (P.t k)
        (lsrStepDir X (lsrCC X y P k) (P.A k) (P.g k)) := by
    rw [hb, lsrFitRay]
    congr 1
    unfold lsrDrift lsrStepDir
    rw [hB, lsrFitD]
  have hsub : y - lsrRay (lsrFit X (P.b k)) (P.t k)
        (lsrStepDir X (lsrCC X y P k) (P.A k) (P.g k)) =
      (y - lsrFit X (P.b k)) -
        lsrScale (P.t k) (lsrStepDir X (lsrCC X y P k) (P.A k) (P.g k)) := by
    ext i
    simp [lsrRay, lsrScale]
    ring
  have hcc : lsrCC X y P (k + 1) j =
      lsrDot (X j) ((y - lsrFit X (P.b k)) -
        lsrScale (P.t k) (lsrStepDir X (lsrCC X y P k) (P.A k) (P.g k))) := by
    change lsrDot (X j) (y - lsrFit X (P.b (k + 1))) = _
    rw [hfit, hsub]
  rw [hcc, lsrDotSub, lsrDotComm (X j) (lsrScale _ _), lsrDotScale,
    lsrDotComm (lsrStepDir X (lsrCC X y P k) (P.A k) (P.g k)) (X j)]
  rfl

lemma w584_active_dot {n m : ℕ} (X : lsrX n m) (c : lsrV m) (A : lsrA m)
    (g : lsrV m) (hface : lsrFace (lsrFlip X (lsrSigns c)) A g)
    {j : Fin m} (hj : j ∈ A) (hcj : c j ≠ 0) :
    lsrDot (X j) (lsrStepDir X c A g) = lsrSign (c j) * lsrGauge A g := by
  have h1 := lsrEqual hface hj
  unfold lsrFlip at h1
  rw [lsrDotScale] at h1
  have hs : lsrSigns c j = lsrSign (c j) := rfl
  rw [hs] at h1
  have h2 := congrArg (fun z => lsrSign (c j) * z) h1
  rw [← mul_assoc, w584_sign_sq hcj, one_mul] at h2
  unfold lsrStepDir
  exact h2

lemma w584_step_ssubset {n m : ℕ} (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m)
    (hP : rqRun lsrMode.ordinary X y P) {k : ℕ} (hk : k + 1 < P.L) :
    P.A k ⊂ P.A (k + 1) := by
  have hkL : k < P.L := Nat.lt_of_succ_lt hk
  obtain ⟨hchoose, htrans⟩ := hP.1.1.2.2 k hkL
  obtain ⟨hCpos, hsup, hAsub, hface, hBif⟩ := hchoose
  have hB : P.B k = P.A k := by
    simpa using hBif
  obtain ⟨hAact, -, htgauge⟩ := hP.2 k hkL
  have hAeq : P.A k = lsrActive (lsrCC X y P k) (P.C k) := hAact (by intro h; cases h)
  rw [hB] at htgauge
  obtain ⟨htpos, hb, γ, hnext, hcase⟩ := htrans
  rw [hB] at hnext
  have hγ : P.t k = γ ∧ ∃ M, lsrSup (lsrCC X y P (k + 1)) M ∧
      P.A (k + 1) = lsrActive (lsrCC X y P (k + 1)) M := by
    rcases hcase with ⟨h1, -, h2⟩ | ⟨h1, -⟩
    · exact ⟨h1, h2⟩
    · exact absurd h1 (by intro h; cases h)
  obtain ⟨htγ, M, hsup', hA'eq⟩ := hγ
  set c := lsrCC X y P k with hc
  set c' := lsrCC X y P (k + 1) with hc'
  set C := P.C k with hC
  set t := P.t k with ht
  set G := lsrGauge (P.A k) (P.g k) with hG
  have hface' : lsrFace (lsrFlip X (lsrSigns c)) (P.A k) (P.g k) := by
    rwa [hB] at hface
  have hGpos : 0 < G := lsrGaugePos hface'
  have hbound0 : 0 ≤ C - t * G := by linarith [htgauge]
  have hstep : ∀ j, c' j = c j - t * lsrDot (X j) (lsrStepDir X c (P.A k) (P.g k)) :=
    fun j => w584_corr_step X y P k hB hb j
  have hactive_abs : ∀ j ∈ P.A k, |c' j| = C - t * G := by
    intro j hj
    have hcj : |c j| = C := by
      have : j ∈ lsrActive c C := hAeq ▸ hj
      simpa [lsrActive] using this
    have hcjne : c j ≠ 0 := by
      intro he
      rw [he] at hcj
      simp at hcj
      linarith
    rw [hstep j, w584_active_dot X c (P.A k) (P.g k) hface' hj hcjne]
    have hsign : lsrSign (c j) * c j = C := by
      unfold lsrSign
      split_ifs with h1 h2
      · rw [abs_of_neg h1] at hcj; linarith
      · rw [abs_of_pos h2] at hcj; linarith
      · exact absurd (le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)) hcjne
    have heq : c j - t * (lsrSign (c j) * G) =
        lsrSign (c j) * (C - t * G) := by
      have h := congrArg (fun z => lsrSign (c j) * z) hsign
      rw [← mul_assoc, w584_sign_sq hcjne, one_mul] at h
      linarith [h]
    rw [heq, abs_mul, abs_of_nonneg hbound0]
    unfold lsrSign
    split_ifs <;> norm_num
    exact absurd (le_antisymm (le_of_not_gt ‹¬0 < c j›) (le_of_not_gt ‹¬c j < 0›)) hcjne
  have hbound : ∀ i, |c' i| ≤ C - t * G := by
    intro i
    by_contra hcon
    push_neg at hcon
    have hiA : i ∉ P.A k := by
      intro hi
      rw [hactive_abs i hi] at hcon
      exact lt_irrefl _ hcon
    have hci : |c i| < C := by
      have h1 : |c i| ≤ C := hsup.1 i
      have h2 : |c i| ≠ C := by
        intro he
        apply hiA
        rw [hAeq]
        simp [lsrActive, he]
      exact lt_of_le_of_ne h1 h2
    set a := lsrDot (X i) (lsrStepDir X c (P.A k) (P.g k)) with ha
    have hhit : ∃ z, lsrHit X c (P.A k) C (P.g k) i z ∧ z < t := by
      rcases lt_abs.mp hcon with hgt | hlt
      · have h1 : C - c i < t * (G - a) := by
          rw [hstep i] at hgt
          linarith
        have hden : 0 < G - a := by
          by_contra hd
          push_neg at hd
          have : t * (G - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htpos.le hd
          have : 0 < C - c i := by
            have := (abs_lt.mp hci).2
            linarith
          linarith
        refine ⟨(C - c i) / (G - a), ⟨hiA, ?_, 1, by norm_num, ?_⟩, ?_⟩
        · apply div_pos _ hden
          have := (abs_lt.mp hci).2
          linarith
        · refine ⟨by simpa [hG] using hden.ne', ?_⟩
          congr 1 <;> ring
        · rw [div_lt_iff₀ hden]
          linarith [h1]
      · have h1 : C + c i < t * (G + a) := by
          rw [hstep i] at hlt
          linarith
        have hden : 0 < G + a := by
          by_contra hd
          push_neg at hd
          have : t * (G + a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htpos.le hd
          have : 0 < C + c i := by
            have := (abs_lt.mp hci).1
            linarith
          linarith
        refine ⟨(C + c i) / (G + a), ⟨hiA, ?_, -1, by norm_num, ?_⟩, ?_⟩
        · apply div_pos _ hden
          have := (abs_lt.mp hci).1
          linarith
        · refine ⟨by simpa [hG] using hden.ne', ?_⟩
          congr 1 <;> ring
        · rw [div_lt_iff₀ hden]
          linarith [h1]
    obtain ⟨z, hitz, hzt⟩ := hhit
    rcases hnext with ⟨⟨i0, hi0⟩, hmin⟩ | ⟨hno, -⟩
    · have := hmin i z hitz
      rw [← htγ] at this
      linarith
    · exact hno i z hitz
  have hMeq : M = C - t * G := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := hsup'.2
      rw [← hj]
      exact hbound j
    · obtain ⟨j, hj⟩ := hface'.ne
      rw [← hactive_abs j hj]
      exact hsup'.1 j
  have hsubset : P.A k ⊆ P.A (k + 1) := by
    intro j hj
    rw [hA'eq, hMeq]
    simp [lsrActive, hactive_abs j hj]
  refine ⟨hsubset, ?_⟩
  intro hsupset
  rcases hnext with ⟨⟨i, hi⟩, -⟩ | ⟨hno, htC⟩
  · obtain ⟨hiA, -, s, hs, hden, ht_eq⟩ := hi
    have hiabs : |c' i| = C - t * G := by
      have h1 : s * c' i = C - t * G := by
        rw [hstep i]
        have h2 : t * (G - s * lsrDot (X i) (lsrStepDir X c (P.A k) (P.g k))) =
            C - s * c i := by
          rw [htγ, ht_eq, hG]
          field_simp
        have hs2 : s * s = 1 := by
          have := congrArg (fun z => z * z) hs
          simpa using this
        nlinarith [h2, hs2]
      have h3 : |c' i| = |s * c' i| := by
        rw [abs_mul, hs, one_mul]
      rw [h3, h1, abs_of_nonneg hbound0]
    have hiA' : i ∈ P.A (k + 1) := by
      rw [hA'eq, hMeq]
      simp [lsrActive, hiabs]
    exact hiA (hsupset hiA')
  · obtain ⟨hchoose', -⟩ := hP.1.1.2.2 (k + 1) hk
    obtain ⟨hCpos', hsup'', -, -, -⟩ := hchoose'
    have htG : t * G = C := by
      have htCG : t = C / G := by
        rw [htγ, htC, hG]
      rw [htCG]
      field_simp [hGpos.ne']
    obtain ⟨j, hj⟩ := hsup''.2
    have h1 := hbound j
    rw [htG] at h1
    simp at h1
    have h2 : |c' j| = 0 := by rw [h1]; simp
    rw [← hc'] at hj
    linarith

lemma w584_card_le {n m : ℕ} (X : lsrX n m) (y : lsrV n) (P : lsrTrack n m)
    (hP : rqRun lsrMode.ordinary X y P) : P.L ≤ m := by
  have hcard : ∀ k, k < P.L → k + 1 ≤ (P.A k).card := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨hchoose, -⟩ := hP.1.1.2.2 0 hk
      obtain ⟨-, -, -, hface, hBif⟩ := hchoose
      have hB : P.B 0 = P.A 0 := by simpa using hBif
      obtain ⟨j, hj⟩ := hface.ne
      rw [hB] at hj
      exact Finset.card_pos.mpr ⟨j, hj⟩
    | succ k ih =>
      intro hk
      have hkL : k < P.L := Nat.lt_of_succ_lt hk
      have h1 := ih hkL
      have h2 := w584_step_ssubset X y P hP hk
      have h3 := Finset.card_lt_card h2
      omega
  rcases Nat.eq_zero_or_pos P.L with hL | hL
  · omega
  · have h1 := hcard (P.L - 1) (by omega)
    have h2 : (P.A (P.L - 1)).card ≤ m := by
      calc (P.A (P.L - 1)).card ≤ Finset.univ.card := Finset.card_le_univ _
      _ = m := by simp
    omega

lemma w584_dot_add {n : ℕ} (x y z : lsrV n) :
    lsrDot x (y + z) = lsrDot x y + lsrDot x z := by
  simp [lsrDot, mul_add, Finset.sum_add_distrib]

lemma w584_loss_add {n : ℕ} (x y : lsrV n) :
    lsrLoss (x + y) = lsrLoss x + 2 * lsrDot x y + lsrLoss y := by
  unfold lsrLoss lsrDot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.add_apply]
  ring

lemma w584_fit_sub {n m : ℕ} (X : lsrX n m) (b p : lsrV m) :
    lsrFit X b - lsrFit X p = lsrFit X (b - p) := by
  ext i
  simp [lsrFit, lsrMix, sub_mul, Finset.sum_sub_distrib]

lemma w584_ols_le {n m : ℕ} (X : lsrX n m) (y : lsrV n) (b p : lsrV m)
    (hols : lsrOLS X y b) :
    lsrLoss (y - lsrFit X b) ≤ lsrLoss (y - lsrFit X p) := by
  have horth : lsrDot (y - lsrFit X b) (lsrFit X (b - p)) = 0 := by
    rw [lsrDotComm, lsrFit, lsrDotMix]
    apply Finset.sum_eq_zero
    intro j _
    have hj : lsrDot (X j) (y - lsrFit X b) = 0 := hols j
    rw [hj, mul_zero]
  have heq : y - lsrFit X p = (y - lsrFit X b) + lsrFit X (b - p) := by
    rw [← w584_fit_sub]
    ext i
    simp [Pi.add_apply, Pi.sub_apply]
  rw [heq, w584_loss_add, horth]
  have := lsrZero (lsrFit X (b - p))
  linarith

lemma w584_div_sqrt_gt {D L a : ℝ} (hL : 0 < L) (hD : 0 < D) (ha : 0 ≤ a)
    (h : a ^ 2 * L < D ^ 2) : a < D / Real.sqrt L := by
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr hL)]
  by_contra hcon
  push_neg at hcon
  have h1 : D ^ 2 ≤ (a * Real.sqrt L) ^ 2 :=
    pow_le_pow_left₀ hD.le hcon 2
  rw [mul_pow, Real.sq_sqrt hL.le] at h1
  linarith

set_option maxRecDepth 9000 in
set_option maxHeartbeats 5000000 in
theorem w584_data :
    pcColumn 2 = 116581000 ∧ pcColumn 8 = 20515036 ∧ pcColumn 10 = 672430000 ∧
    pcProd 2 2 = 31609985000000 ∧ pcProd 2 8 = 5456413961000 ∧
    pcProd 2 10 = 186167650000000 ∧ pcProd 8 8 = 964221641496 ∧
    pcProd 8 10 = 32215260230000 ∧ pcProd 10 10 = 1285092100000000 := by
  decide

set_option maxRecDepth 8000 in
lemma w584_numeric :
    940 < lsrDot (lsrDiab 2) lsrResp ∧
    910 < lsrDot (lsrDiab 8) lsrResp ∧
    lsrDot (lsrDiab 2) (lsrDiab 8) < 45 / 100 ∧
    lsrLoss (lsrDiab 2) = 1 ∧ lsrLoss (lsrDiab 8) = 1 ∧
    0 < lsrLoss lsrResp ∧ lsrLoss lsrResp < 2630000 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := w584_data
  have hresp : lsrResp = pcVec 10 := rfl
  have hcorr : ∀ j : Fin 10, lsrDot (lsrDiab j) lsrResp =
      lsrDot (pcVec j.val) (pcVec 10) / Real.sqrt (lsrLoss (pcVec j.val)) := by
    intro j
    rw [hresp]
    change lsrDot (lsrScale (Real.sqrt (lsrLoss (pcVec j.val)))⁻¹ (pcVec j.val))
      (pcVec 10) = _
    rw [lsrDotScale, div_eq_mul_inv, mul_comm]
  have hd22 : lsrDot (pcVec 2) (pcVec 2) =
      (442 * 31609985000000 - 116581000 * 116581000) / 44200000000 := by
    rw [pcCenter, h1, h4]; norm_num
  have hd28 : lsrDot (pcVec 2) (pcVec 8) =
      (442 * 5456413961000 - 116581000 * 20515036) / 44200000000 := by
    rw [pcCenter, h1, h2, h5]; norm_num
  have hd210 : lsrDot (pcVec 2) (pcVec 10) =
      (442 * 186167650000000 - 116581000 * 672430000) / 44200000000 := by
    rw [pcCenter, h1, h3, h6]; norm_num
  have hd88 : lsrDot (pcVec 8) (pcVec 8) =
      (442 * 964221641496 - 20515036 * 20515036) / 44200000000 := by
    rw [pcCenter, h2, h7]; norm_num
  have hd810 : lsrDot (pcVec 8) (pcVec 10) =
      (442 * 32215260230000 - 20515036 * 672430000) / 44200000000 := by
    rw [pcCenter, h2, h3, h8]; norm_num
  have hd1010 : lsrDot (pcVec 10) (pcVec 10) =
      (442 * 1285092100000000 - 672430000 * 672430000) / 44200000000 := by
    rw [pcCenter, h3, h9]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcorr 2]
    simp only [show ((2 : Fin 10) : ℕ) = 2 from rfl]
    refine w584_div_sqrt_gt ?_ ?_ ?_ ?_
    · rw [show lsrLoss (pcVec 2) = lsrDot (pcVec 2) (pcVec 2) from rfl, hd22]
      norm_num
    · rw [hd210]; norm_num
    · norm_num
    · rw [show lsrLoss (pcVec 2) = lsrDot (pcVec 2) (pcVec 2) from rfl, hd22, hd210]
      norm_num
  · rw [hcorr 8]
    simp only [show ((8 : Fin 10) : ℕ) = 8 from rfl]
    refine w584_div_sqrt_gt ?_ ?_ ?_ ?_
    · rw [show lsrLoss (pcVec 8) = lsrDot (pcVec 8) (pcVec 8) from rfl, hd88]
      norm_num
    · rw [hd810]; norm_num
    · norm_num
    · rw [show lsrLoss (pcVec 8) = lsrDot (pcVec 8) (pcVec 8) from rfl, hd88, hd810]
      norm_num
  · have h := pcBound (x := lsrDot (pcVec 2) (pcVec 8))
      (z := lsrLoss (pcVec 2)) (w := lsrLoss (pcVec 8)) (a := 2 / 5) (b := 45 / 100)
      (by rw [show lsrLoss (pcVec 2) = lsrDot (pcVec 2) (pcVec 2) from rfl, hd22]; norm_num) (by rw [show lsrLoss (pcVec 8) = lsrDot (pcVec 8) (pcVec 8) from rfl, hd88]; norm_num)
      (by rw [hd28]; norm_num) (by norm_num) (by norm_num)
      (by rw [show lsrLoss (pcVec 2) = lsrDot (pcVec 2) (pcVec 2) from rfl, show lsrLoss (pcVec 8) = lsrDot (pcVec 8) (pcVec 8) from rfl, hd22, hd88, hd28]; norm_num)
      (by rw [show lsrLoss (pcVec 2) = lsrDot (pcVec 2) (pcVec 2) from rfl, show lsrLoss (pcVec 8) = lsrDot (pcVec 8) (pcVec 8) from rfl, hd22, hd88, hd28]; norm_num)
    rw [pcNorm]
    simp only [show (2 : Fin 10).val = 2 from rfl, show (8 : Fin 10).val = 8 from rfl]
    exact h.2
  · rw [lsrLoss, pcNorm]
    simp only [show (2 : Fin 10).val = 2 from rfl]
    rw [show lsrLoss (pcVec 2) = lsrDot (pcVec 2) (pcVec 2) from rfl, hd22,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  · rw [lsrLoss, pcNorm]
    simp only [show (8 : Fin 10).val = 8 from rfl]
    rw [show lsrLoss (pcVec 8) = lsrDot (pcVec 8) (pcVec 8) from rfl, hd88,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  · rw [hresp, lsrLoss, hd1010]; norm_num
  · rw [hresp, lsrLoss, hd1010]; norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma w584_mu_bound (P : lsrTrack 442 10)
    (hP : rqRun lsrMode.ordinary lsrDiab lsrResp P) (hL10 : 10 ≤ P.L) :
    (4165 / 10000 : ℝ) * lsrLoss lsrResp ≤ lsrLoss (lsrFit lsrDiab (P.b 10)) ∧
    lsrLoss (lsrFit lsrDiab (P.b 10)) +
      lsrLoss (lsrResp - lsrFit lsrDiab (P.b 10)) = lsrLoss lsrResp := by
  set μ := lsrFit lsrDiab (P.b 10) with hμ
  set ε := lsrResp - μ with hε
  have hLle : P.L ≤ 10 := w584_card_le lsrDiab lsrResp P hP
  have hL : P.L = 10 := le_antisymm hLle hL10
  have hols : lsrOLS lsrDiab lsrResp (P.b 10) := by
    have h1 := hP.1.2
    rw [hL] at h1
    exact h1
  obtain ⟨hcorr2, hcorr8, hdot28, hloss2, hloss8, hlossypos, hlossy⟩ := w584_numeric
  have horth : lsrDot μ ε = 0 := by
    rw [hμ, lsrFit, lsrDotMix]
    apply Finset.sum_eq_zero
    intro j _
    have hj : lsrDot (lsrDiab j) ε = 0 := hols j
    rw [hj, mul_zero]
  have hd_eq : lsrLoss μ + lsrLoss ε = lsrLoss lsrResp := by
    have h1 : lsrResp = μ + ε := by
      rw [hε]
      ext i
      simp [Pi.add_apply, Pi.sub_apply]
    conv_rhs => rw [h1]
    rw [w584_loss_add, horth]
    ring
  have hbstar : ∃ p : lsrV 10, lsrFit lsrDiab p =
      lsrScale 675 (lsrDiab 2) + lsrScale 615 (lsrDiab 8) := by
    refine ⟨fun j => if j = 2 then 675 else if j = 8 then 615 else 0, ?_⟩
    ext i
    unfold lsrFit lsrMix
    rw [← Finset.add_sum_erase Finset.univ
      (fun j => (if j = 2 then (675 : ℝ) else if j = 8 then 615 else 0) *
        lsrDiab j i) (Finset.mem_univ 2)]
    rw [← Finset.add_sum_erase (Finset.univ.erase 2)
      (fun j => (if j = 2 then (675 : ℝ) else if j = 8 then 615 else 0) *
        lsrDiab j i) (a := 8) (by simp)]
    have hzero : ∑ j ∈ (Finset.univ.erase 2).erase 8,
        (if j = 2 then (675 : ℝ) else if j = 8 then 615 else 0) * lsrDiab j i = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, true_and] at hj
      rw [if_neg hj.2.1, if_neg hj.1, zero_mul]
    rw [hzero]
    simp [lsrScale, Pi.add_apply]
  obtain ⟨p, hp⟩ := hbstar
  have hols_le := w584_ols_le lsrDiab lsrResp (P.b 10) p hols
  rw [hp] at hols_le
  have hvexpand : lsrLoss (lsrResp -
        (lsrScale 675 (lsrDiab 2) + lsrScale 615 (lsrDiab 8))) =
      lsrLoss lsrResp - 2 * (675 * lsrDot (lsrDiab 2) lsrResp +
        615 * lsrDot (lsrDiab 8) lsrResp) +
        (675 ^ 2 + 615 ^ 2 + 2 * 675 * 615 * lsrDot (lsrDiab 2) (lsrDiab 8)) := by
    rw [lsrLossEq, w584_loss_add, lsrScaleLoss, lsrScaleLoss, hloss2, hloss8]
    have hdotv : lsrDot lsrResp (lsrScale 675 (lsrDiab 2) + lsrScale 615 (lsrDiab 8)) =
        675 * lsrDot (lsrDiab 2) lsrResp + 615 * lsrDot (lsrDiab 8) lsrResp := by
      rw [w584_dot_add, lsrDotComm lsrResp (lsrScale 675 (lsrDiab 2)),
        lsrDotComm lsrResp (lsrScale 615 (lsrDiab 8)), lsrDotScale, lsrDotScale,
        lsrDotComm (lsrDiab 2) lsrResp, lsrDotComm (lsrDiab 8) lsrResp]
    have hdot28' : lsrDot (lsrScale 675 (lsrDiab 2)) (lsrScale 615 (lsrDiab 8)) =
        675 * 615 * lsrDot (lsrDiab 2) (lsrDiab 8) := by
      rw [lsrDotScale, lsrDotComm (lsrDiab 2) (lsrScale 615 (lsrDiab 8)),
        lsrDotScale, lsrDotComm (lsrDiab 8) (lsrDiab 2)]
      ring
    rw [hdotv, hdot28']
    ring
  rw [hvexpand] at hols_le
  have hμbound : (4165 / 10000 : ℝ) * lsrLoss lsrResp ≤ lsrLoss μ := by
    rw [← hμ, ← hε] at hols_le
    generalize lsrLoss μ = a at hols_le hd_eq ⊢
    generalize lsrLoss ε = b at hols_le hd_eq
    generalize lsrLoss lsrResp = yy at hols_le hd_eq hlossy ⊢
    generalize lsrDot (lsrDiab 2) lsrResp = c2 at hols_le hcorr2
    generalize lsrDot (lsrDiab 8) lsrResp = c8 at hols_le hcorr8
    generalize lsrDot (lsrDiab 2) (lsrDiab 8) = c28 at hols_le hdot28
    have h1 : 675 * 940 < 675 * c2 := by linarith only [hcorr2]
    have h2 : 615 * 910 < 615 * c8 := by linarith only [hcorr8]
    have h3 : 2 * 675 * 615 * c28 < 2 * 675 * 615 * (45 / 100) := by
      linarith only [hdot28]
    linarith only [hols_le, hd_eq, h1, h2, h3, hlossy]
  exact ⟨hμbound, hd_eq⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem solution : ¬ Audit.A4017.claim_46 := by
  intro h
  obtain ⟨-, -, -, -, hord⟩ := h
  obtain ⟨⟨P, hP⟩, hPall⟩ := hord
  obtain ⟨⟨Q, hQ⟩, hQall⟩ := hPall P hP
  obtain ⟨⟨R, hR⟩, hRall⟩ := hQall Q hQ
  have hprops := hRall R hR
  dsimp only at hprops
  set μ := lsrFit lsrDiab (P.b 10) with hμ
  set ε := lsrResp - μ with hε
  obtain ⟨hL10, -, -, -, -, -, hratio⟩ := hprops
  have hbound := w584_mu_bound P hP hL10
  rw [← hμ, ← hε] at hbound
  have hratio2 : lsrLoss μ / (lsrLoss μ + lsrLoss ε) < 4165 / 10000 := hratio.2
  rw [hbound.2] at hratio2
  have hlossypos : 0 < lsrLoss lsrResp := w584_numeric.2.2.2.2.2.1
  rw [div_lt_iff₀ hlossypos] at hratio2
  generalize lsrLoss μ = a at hbound hratio2
  generalize lsrLoss lsrResp = yy at hbound hratio2
  linarith only [hbound.1, hratio2]

end Sub.S9707
