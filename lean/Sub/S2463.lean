import Mathlib
import Audit.A2450

set_option autoImplicit false

namespace Sub.S2463

/-- Auxiliary: a positive number has at least one decimal digit. -/
theorem decLen_pos (n : Nat) (hn : 1 <= n) : 1 <= Audit.A2450.decLen n := by
  have hlen : Audit.A2450.decLen n = Nat.log 10 n + 1 := by
    unfold Audit.A2450.decLen
    exact Nat.length_digits 10 n (by norm_num) (by omega)
  omega

/-- Auxiliary: with p < revB 10 p and revB 10 p < 10^(m+1), the reverse has m+1 digits. -/
theorem decLen_revB_eq (p m : Nat) (hdec : Audit.A2450.decLen p = m + 1)
    (hp2 : 2 <= p) (hplt : p < Audit.A2450.revB 10 p) (hrevlt : Audit.A2450.revB 10 p < 10 ^ (m + 1)) :
    Audit.A2450.decLen (Audit.A2450.revB 10 p) = m + 1 := by
  have hpchars := (Audit.A2450.prove_claim_3 p (m + 1) (by omega) (by omega)).mp hdec
  have hpm : 10 ^ m <= p := by simpa using hpchars.1
  exact (Audit.A2450.prove_claim_3 (Audit.A2450.revB 10 p) (m + 1) (by omega) (by omega)).mpr
    ⟨by omega, hrevlt⟩

theorem solution : Audit.A2450.claim_14 := by
  intro p m f q beta ell hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq hqdec
  have hp2 : 2 <= p := hp.two_le
  have hq2 : 2 <= q := hq.two_le
  -- revB upper bound, as in the Lemma 3.2/3.3 work
  have hlen : (Nat.digits 10 p).reverse.length = m + 1 := by
    rw [List.length_reverse]
    simpa [Audit.A2450.decLen] using hdec
  have hdig : forall x, x ∈ (Nat.digits 10 p).reverse -> x < 10 := by
    intro x hx
    exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hx)
  have hrevlt : Audit.A2450.revB 10 p < 10 ^ (m + 1) := by
    show Nat.ofDigits 10 (Nat.digits 10 p).reverse < 10 ^ (m + 1)
    calc Nat.ofDigits 10 (Nat.digits 10 p).reverse
        < 10 ^ (Nat.digits 10 p).reverse.length :=
          Nat.ofDigits_lt_base_pow_length (by norm_num) hdig
      _ = 10 ^ (m + 1) := by rw [hlen]
  have hrevdec : Audit.A2450.decLen (Audit.A2450.revB 10 p) = m + 1 :=
    decLen_revB_eq p m hdec hp2 hplt hrevlt
  -- f and q^beta are positive
  have hf1 : 1 <= f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, Nat.zero_mul] at hfac
      omega
    · exact h
  have hqb1 : 1 <= q ^ beta := by
    have h : 0 < q ^ beta := pow_pos (by omega : (0 : Nat) < q) beta
    omega
  have hA1 : 1 <= Audit.A2450.decLen f := decLen_pos f hf1
  have hB1 : 1 <= Audit.A2450.decLen (q ^ beta) := decLen_pos (q ^ beta) hqb1
  -- Lemma 2.3 applied to r(p) = f * q^beta
  have h23 := Audit.A2450.prove_claim_4 f (q ^ beta) hf1 hqb1
  have hEq : m + 1 = Audit.A2450.decLen f + Audit.A2450.decLen (q ^ beta) -
      (if Audit.A2450.revB 10 p < 10 ^ (Audit.A2450.decLen f + Audit.A2450.decLen (q ^ beta) - 1)
        then (1 : Nat) else 0) := by
    rw [← hrevdec, hfac]
    exact h23.1
  -- (iii) L(q^beta) >= ell, from Lemma 2.1 and q <= q^beta
  have hell1 : 1 <= ell := by
    have hlenq : Audit.A2450.decLen q = Nat.log 10 q + 1 := by
      unfold Audit.A2450.decLen
      exact Nat.length_digits 10 q (by norm_num) (by omega)
    omega
  have hqle : q <= q ^ beta :=
    Nat.le_of_dvd (pow_pos (by omega) beta) (dvd_pow_self q (by omega))
  have hBge : ell <= Audit.A2450.decLen (q ^ beta) := by
    have hmono := Audit.A2450.prove_claim_2 q (q ^ beta) hqle
    omega
  -- (vi) the sharp Lemma 2.4 bound on L(q^beta)
  have hBge2 : beta * (ell - 1) + 1 <= Audit.A2450.decLen (q ^ beta) := by
    have hcard : (Finset.range beta).card = beta := Finset.card_range beta
    have h5 := Audit.A2450.prove_claim_5 Nat (Finset.range beta) (fun _ => q)
      (by rw [hcard]; omega) (fun i _ => by omega)
    rw [hcard] at h5
    have hsum : (∑ i ∈ Finset.range beta, Audit.A2450.decLen q) = beta * ell := by
      simp [hqdec, hcard]
    have hprod : (∏ i ∈ Finset.range beta, q) = q ^ beta := by
      simp [hcard]
    rw [hsum, hprod] at h5
    have hid : beta * ell - (beta - 1) = beta * (ell - 1) + 1 := by
      have h1 : beta * (ell - 1) + beta = beta * ell := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      omega
    rw [hid] at h5
    exact h5
  have h11 := Audit.A2450.prove_claim_11 p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1
    hdvd hmaxdvd hmaxq
  have h8 := Audit.A2450.prove_claim_8 f hf1
  have hiii : ell <= Audit.A2450.decLen (q ^ beta) := hBge
  have hiv : Audit.A2450.decLen f <= m + 1 := by
    by_cases hcond : Audit.A2450.revB 10 p <
        10 ^ (Audit.A2450.decLen f + Audit.A2450.decLen (q ^ beta) - 1)
    · simp only [hcond, ite_true] at hEq
      omega
    · simp only [hcond, ite_false] at hEq
      omega
  have hv5 : Audit.A2450.decLen f <= m + 2 - ell := by
    by_cases hcond : Audit.A2450.revB 10 p <
        10 ^ (Audit.A2450.decLen f + Audit.A2450.decLen (q ^ beta) - 1)
    · simp only [hcond, ite_true] at hEq
      omega
    · simp only [hcond, ite_false] at hEq
      omega
  have hvi : Audit.A2450.decLen f <= m + 1 - beta * (ell - 1) := by
    by_cases hcond : Audit.A2450.revB 10 p <
        10 ^ (Audit.A2450.decLen f + Audit.A2450.decLen (q ^ beta) - 1)
    · simp only [hcond, ite_true] at hEq
      omega
    · simp only [hcond, ite_false] at hEq
      omega
  have hvii : Audit.A2450.decLen (p - q - beta) <= m + 2 - ell := by
    have h31 := h11.2.2.2
    have h27 := h8.2
    omega
  refine ⟨?_, ?_, hiii, hiv, hv5, hvi, hvii⟩
  · by_cases hcond : Audit.A2450.revB 10 p <
        10 ^ (Audit.A2450.decLen f + Audit.A2450.decLen (q ^ beta) - 1)
    · simp only [hcond, ite_true] at hEq ⊢
      omega
    · simp only [hcond, ite_false] at hEq ⊢
      omega
  · by_cases hcond : Audit.A2450.revB 10 p <
        10 ^ (Audit.A2450.decLen f + Audit.A2450.decLen (q ^ beta) - 1)
    · simp only [hcond, ite_true] at hEq ⊢
      omega
    · simp only [hcond, ite_false] at hEq ⊢
      omega

end Sub.S2463
