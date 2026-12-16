import Mathlib
import Audit.A2516
import Audit.A2516s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2516s1

open PowerSeries Finset

private lemma smeval_descPochhammer_eq_fallR (x : ℝ) (n : ℕ) :
    (descPochhammer ℤ n).smeval x = Audit.A2516s1.fallR x n := by
  induction n with
  | zero => simp [Audit.A2516s1.fallR]
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Audit.A2516s1.fallR]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

private lemma onePlusPow_eq_binP (x : ℝ) :
    Audit.A2516s1.onePlusPow x = Audit.A2516.binP x := by
  ext n
  rw [Audit.A2516s1.onePlusPow, coeff_mk, Audit.A2516.binP, binomialSeries_coeff, smul_eq_mul,
    mul_one, Ring.choose_eq_smul, smeval_descPochhammer_eq_fallR, smul_eq_mul, div_eq_inv_mul]

private lemma logLamDivTSer_eq_dropX_logD (lam : ℝ) :
    Audit.A2516s1.logLamDivTSer lam = Audit.A2516.dropX (Audit.A2516.logD lam) := by
  ext n
  rw [Audit.A2516s1.logLamDivTSer, coeff_mk, Audit.A2516.dropX, coeff_mk, Audit.A2516.logD,
    coeff_C_mul, map_sub, coeff_one, ite_eq_right (fun h => absurd h (Nat.succ_ne_zero n)), sub_zero,
    ← onePlusPow_eq_binP, Audit.A2516s1.onePlusPow, coeff_mk]
  ring

private lemma tOverLogSer_eq_uD (lam : ℝ) :
    Audit.A2516s1.tOverLogSer lam = Audit.A2516.uD lam := by
  rw [Audit.A2516s1.tOverLogSer, Audit.A2516.uD, logLamDivTSer_eq_dropX_logD]

private lemma bDeg_eq_eg_littleB (lam : ℝ) (r : ℕ) (x : ℝ) (n : ℕ) :
    Audit.A2516s1.bDeg lam r x n = Audit.A2516.eg (Audit.A2516.littleB lam x r) n := by
  rw [Audit.A2516s1.bDeg, Audit.A2516.eg, Audit.A2516.littleB, tOverLogSer_eq_uD,
    onePlusPow_eq_binP]

private lemma one_add_X_mul_inv : (1 + X : ℝ⟦X⟧) * (1 + X)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp

private lemma binP_one_eq : Audit.A2516.binP 1 = 1 + X := by
  simpa [Audit.A2516.binP] using (binomialSeries_nat (R := ℝ) (A := ℝ) 1)

private lemma binP_neg_one_eq : Audit.A2516.binP (-1) = (1 + X)⁻¹ := by
  have h : (1 + X : ℝ⟦X⟧) * Audit.A2516.binP (-1) = 1 := by
    rw [← binP_one_eq, Audit.A2516.binAdd]
    norm_num [Audit.A2516.binP, binomialSeries_zero]
  calc
    Audit.A2516.binP (-1) = (1 + X)⁻¹ * ((1 + X) * Audit.A2516.binP (-1)) := by
      rw [← mul_assoc, mul_comm (1 + X)⁻¹ (1 + X), one_add_X_mul_inv, one_mul]
    _ = (1 + X)⁻¹ := by rw [h, mul_one]

private lemma dropX_binP_diff :
    Audit.A2516.dropX (Audit.A2516.binP 1 - Audit.A2516.binP (-1)) = (2 + X) * (1 + X)⁻¹ := by
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℝ))
  have h0 : constantCoeff (Audit.A2516.binP 1 - Audit.A2516.binP (-1)) = 0 := by
    rw [map_sub, Audit.A2516.binZ, Audit.A2516.binZ, sub_self]
  rw [Audit.A2516.dropId h0, binP_one_eq, binP_neg_one_eq]
  calc
    (1 + X : ℝ⟦X⟧) - (1 + X)⁻¹ = ((1 + X) * (1 + X) - 1) * (1 + X)⁻¹ := by
      rw [sub_mul, mul_assoc, one_add_X_mul_inv, mul_one, one_mul]
    _ = X * ((2 + X) * (1 + X)⁻¹) := by ring

private lemma degType2Factor_eq (lam : ℝ) :
    Audit.A2516s1.degType2Factor lam =
      Audit.A2516.dropX (Audit.A2516.binP 1 - Audit.A2516.binP (-1)) * Audit.A2516.uD lam := by
  rw [Audit.A2516s1.degType2Factor, Audit.A2516s1.xSer, dropX_binP_diff, tOverLogSer_eq_uD]

private lemma bStarDeg_eq_eg_starB (lam x : ℝ) (n : ℕ) :
    Audit.A2516s1.bStarDeg lam x n = Audit.A2516.eg (Audit.A2516.starB lam x 1) n := by
  rw [Audit.A2516s1.bStarDeg, Audit.A2516.eg, Audit.A2516.starB, pow_one, degType2Factor_eq,
    onePlusPow_eq_binP]

private lemma expSer_eq_rescale_exp (x : ℝ) :
    Audit.A2516s1.expSer x = rescale x (exp ℝ) := by
  ext n
  rw [Audit.A2516s1.expSer, coeff_mk, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

private lemma expDiffDivSer_eq :
    Audit.A2516s1.expDiffDivSer =
      Audit.A2516.dropX (exp ℝ - rescale (-1 : ℝ) (exp ℝ)) := by
  ext n
  rw [Audit.A2516s1.expDiffDivSer, coeff_mk, Audit.A2516.dropX, coeff_mk, map_sub,
    coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]
  ring

private lemma type2Bern_eq_eg_bigStar (x : ℝ) (n : ℕ) :
    Audit.A2516s1.type2Bern x n = Audit.A2516.eg (Audit.A2516.bigStar x) n := by
  rw [Audit.A2516s1.type2Bern, Audit.A2516.eg, Audit.A2516.bigStar, expDiffDivSer_eq,
    expSer_eq_rescale_exp]

private lemma stirling2_eq_conn (n k : ℕ) :
    Audit.A2516s1.stirling2 n k = Audit.A2516.conn (exp ℝ - 1) n k := by
  rw [Audit.A2516s1.stirling2, Audit.A2516.conn, Audit.A2516.eg, sub_eq_add_neg, add_pow]
  have hcoeff : coeff n (∑ j ∈ range (k + 1), exp ℝ ^ j * (-1) ^ (k - j) * (k.choose j : ℝ⟦X⟧)) =
      ∑ j ∈ range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) *
        ((j : ℝ) ^ n / (n.factorial : ℝ)) := by
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    rw [exp_pow_eq_rescale_exp, show (-1 : ℝ⟦X⟧) ^ (k - j) = C ((-1 : ℝ) ^ (k - j)) by simp,
      show (k.choose j : ℝ⟦X⟧) = C (k.choose j : ℝ) by simp,
      mul_assoc, ← map_mul, mul_comm _ (C _), coeff_C_mul, coeff_rescale, coeff_exp]
    simp [div_eq_mul_inv]
  rw [hcoeff, mul_sum, div_eq_inv_mul, mul_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

private lemma conj1 (lam x : ℝ) :
    Audit.A2516s1.degType2Factor lam * Audit.A2516s1.onePlusPow x =
      Audit.A2516s1.tOverLogSer lam * Audit.A2516s1.onePlusPow x *
        (1 + (1 + Audit.A2516s1.xSer)⁻¹) := by
  rw [Audit.A2516s1.degType2Factor, Audit.A2516s1.xSer]
  have h : (2 + X : ℝ⟦X⟧) * (1 + X)⁻¹ = 1 + (1 + X)⁻¹ := by
    rw [show (2 + X : ℝ⟦X⟧) = (1 + X) + 1 by ring, add_mul, one_add_X_mul_inv, one_mul]
  rw [h]
  ring

private lemma conj2 (lam x : ℝ) :
    Audit.A2516s1.degType2Factor lam * Audit.A2516s1.onePlusPow x =
      Audit.A2516s1.tOverLogSer lam * Audit.A2516s1.onePlusPow x +
        Audit.A2516s1.tOverLogSer lam * Audit.A2516s1.onePlusPow (x - 1) := by
  rw [conj1, mul_add, mul_one]
  congr 1
  have hadd : Audit.A2516.binP x = Audit.A2516.binP (x - 1) * (1 + X) := by
    rw [← binP_one_eq, Audit.A2516.binAdd, sub_add_cancel]
  have hx : Audit.A2516s1.onePlusPow x * (1 + Audit.A2516s1.xSer)⁻¹ =
      Audit.A2516s1.onePlusPow (x - 1) := by
    rw [onePlusPow_eq_binP, onePlusPow_eq_binP, Audit.A2516s1.xSer, hadd, mul_assoc,
      one_add_X_mul_inv, mul_one]
  calc
    Audit.A2516s1.tOverLogSer lam * Audit.A2516s1.onePlusPow x * (1 + Audit.A2516s1.xSer)⁻¹
        = Audit.A2516s1.tOverLogSer lam *
            (Audit.A2516s1.onePlusPow x * (1 + Audit.A2516s1.xSer)⁻¹) := by ring
    _ = Audit.A2516s1.tOverLogSer lam * Audit.A2516s1.onePlusPow (x - 1) := by rw [hx]

theorem solution : Audit.A2516.claim_1 ↔ Audit.A2516s1.claim_1 := by
  constructor
  · intro h lam x n r hlam hr
    obtain ⟨h1, h2⟩ := h lam hlam x n
    refine ⟨conj1 lam x, conj2 lam x, ?_, ?_⟩
    · simpa [bStarDeg_eq_eg_starB, bDeg_eq_eg_littleB] using h1
    · have h2r := h2 r (Nat.succ_le_of_lt hr)
      simpa [bDeg_eq_eg_littleB, stirling2_eq_conn, type2Bern_eq_eg_bigStar, mul_div_assoc] using h2r
  · intro h a ha x n
    constructor
    · have h1 := (h a x n 1 ha one_pos).2.2.1
      simpa [bStarDeg_eq_eg_starB, bDeg_eq_eg_littleB] using h1
    · intro r hr
      have h2 := (h a x n r ha (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)).2.2.2
      simpa [bDeg_eq_eg_littleB, stirling2_eq_conn, type2Bern_eq_eg_bigStar, mul_div_assoc] using h2

end Sub.S2516s1
