import Audit.A4185

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6311

/-
  Refutation of Audit.A4185.claim_29 (arXiv:cs/0511072 Theorem 4.4):
  The statement quantifies over all R in (0, 1) and all epsilon > 0 without an upper bound on epsilon.
  For any positive constants Ctime and Calphabet, choosing R = 1/2 and epsilon = max 2 (Calphabet + 1)
  gives epsilon^2 >= 4 > 1 and 0 < Calphabet / epsilon^2 < 1.
  Then for any valid folded Reed-Solomon code d with block length N = (q - 1) / m and folding m >= 1,
  we have q >= 2, q^m >= q > N, whereas (N / epsilon^2)^(Calphabet / epsilon^2) <= max 1 N < q^m,
  contradicting the claimed alphabet upper bound q^m <= (N / epsilon^2)^(Calphabet / epsilon^2).
-/

theorem solution : ¬ Audit.A4185.claim_29 := by
  intro h
  obtain ⟨Ctime, Calphabet, _, hCalph_pos, hspec⟩ := h
  let ε : ℝ := max 2 (Calphabet + 1)
  have hε_ge2 : (2 : ℝ) ≤ ε := le_max_left _ _
  have hε_gt_C : Calphabet < ε := lt_of_lt_of_le (by linarith) (le_max_right 2 (Calphabet + 1))
  have hε_pos : (0 : ℝ) < ε := by linarith
  have hε2_ge4 : (4 : ℝ) ≤ ε ^ 2 := by nlinarith
  have hε2_pos : (0 : ℝ) < ε ^ 2 := by positivity
  have hexp_nonneg : (0 : ℝ) ≤ Calphabet / ε ^ 2 := by positivity
  have hexp_le_one : Calphabet / ε ^ 2 ≤ 1 := by
    rw [div_le_one hε2_pos]
    nlinarith
  obtain ⟨p, family, _, _, _, _, _, _, hall⟩ :=
    hspec (1 / 2) ε (by norm_num) (by norm_num) hε_pos
  let d := family 0
  have hd := hall 0
  have hfold : 0 < d.folding := hd.1.2.2.2.1
  have hq : 1 < d.q := by
    let _ := d.field
    let _ := d.finite
    exact Fintype.one_lt_card
  have hq_le_pow : d.q ≤ d.q ^ d.folding := Nat.le_self_pow hfold.ne' d.q
  have hlen_lt_q : d.length < d.q := by
    change (d.q - 1) / d.folding < d.q
    have hdiv : (d.q - 1) / d.folding ≤ d.q - 1 := Nat.div_le_self (d.q - 1) d.folding
    omega
  have hlen_lt_pow : d.length < d.q ^ d.folding := lt_of_lt_of_le hlen_lt_q hq_le_pow
  have hone_lt_pow : 1 < d.q ^ d.folding := lt_of_lt_of_le hq hq_le_pow
  have hbound : ((d.q ^ d.folding : ℕ) : ℝ) ≤ ((d.length : ℝ) / ε ^ 2) ^ (Calphabet / ε ^ 2) :=
    hd.2.2.1
  by_cases hbase : (d.length : ℝ) / ε ^ 2 ≤ 1
  · have hrpow_le_one : ((d.length : ℝ) / ε ^ 2) ^ (Calphabet / ε ^ 2) ≤ 1 :=
      Real.rpow_le_one (by positivity) hbase hexp_nonneg
    have hpow_le_one : ((d.q ^ d.folding : ℕ) : ℝ) ≤ 1 := le_trans hbound hrpow_le_one
    have hpow_le_one_nat : d.q ^ d.folding ≤ 1 := by exact_mod_cast hpow_le_one
    omega
  · push Not at hbase
    have hrpow_le_base :
        ((d.length : ℝ) / ε ^ 2) ^ (Calphabet / ε ^ 2) ≤ (d.length : ℝ) / ε ^ 2 := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (le_of_lt hbase) hexp_le_one
      rwa [Real.rpow_one] at h1
    have hbase_le_len : (d.length : ℝ) / ε ^ 2 ≤ (d.length : ℝ) :=
      div_le_self (Nat.cast_nonneg d.length) (by linarith)
    have hpow_le_len : ((d.q ^ d.folding : ℕ) : ℝ) ≤ (d.length : ℝ) :=
      le_trans hbound (le_trans hrpow_le_base hbase_le_len)
    have hpow_le_len_nat : d.q ^ d.folding ≤ d.length := by exact_mod_cast hpow_le_len
    omega

end Sub.S6311
