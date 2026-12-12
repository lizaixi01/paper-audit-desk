import Mathlib
import Audit.A2450

set_option autoImplicit false

namespace Sub.S2461

/-- Auxiliary: a number at least 10^(m-1) has at least m decimal digits. -/
theorem decLen_ge_of_pow (n m : Nat) (hn : 1 <= n) (hm : 1 <= m) (h : 10 ^ (m - 1) <= n) :
    m <= Audit.A2450.decLen n := by
  have hlen : Audit.A2450.decLen n = Nat.log 10 n + 1 := by
    unfold Audit.A2450.decLen
    exact Nat.length_digits 10 n (by norm_num) (by omega)
  have hpos : 1 <= Audit.A2450.decLen n := by omega
  have hb := (Audit.A2450.prove_claim_3 n (Audit.A2450.decLen n) hn hpos).mp rfl
  by_contra hcon
  push Not at hcon
  have hle : 10 ^ Audit.A2450.decLen n <= 10 ^ (m - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  omega

/-- Auxiliary arithmetic: 4 * (m + 1) is below 10^(m-1) once m is at least 4. -/
theorem four_mul_le_pow : forall m : Nat, 4 <= m -> 4 * (m + 1) <= 10 ^ (m - 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 10 ^ (k + 1 - 1) = 10 ^ k := by rw [Nat.add_sub_cancel]
    rw [hstep]
    have hsplit : 4 * (k + 1 + 1) = 4 * (k + 1) + 4 := by ring
    rw [hsplit]
    have hpk : 10 ^ k = 10 ^ (k - 1) * 10 := by
      rw [← Nat.pow_succ]
      congr 1
      omega
    omega

theorem solution : Audit.A2450.claim_13 := by
  intro p m f q beta ell hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq hqdec hlell
  have hp2 : 2 <= p := hp.two_le
  have hq2 : 2 <= q := hq.two_le
  have hrevpos : 0 < Audit.A2450.revB 10 p := by omega
  have hqble : q ^ beta <= Audit.A2450.revB 10 p := Nat.le_of_dvd hrevpos hdvd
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
  have h2b : 2 ^ beta < 10 ^ (m + 1) := by
    have h1 : 2 ^ beta <= q ^ beta := Nat.pow_le_pow_left hq2 beta
    omega
  have hbeta4 : beta < 4 * (m + 1) := by
    by_contra hcon
    push Not at hcon
    have hmono : 2 ^ (4 * (m + 1)) <= 2 ^ beta :=
      Nat.pow_le_pow_right (by norm_num) hcon
    have heq : 2 ^ (4 * (m + 1)) = 16 ^ (m + 1) := by
      rw [Nat.pow_mul]
    have h16 : 10 ^ (m + 1) <= 16 ^ (m + 1) :=
      Nat.pow_le_pow_left (by norm_num) (m + 1)
    have hbig : 10 ^ (m + 1) <= 2 ^ beta := h16.trans (heq ▸ hmono)
    omega
  have hbeta : beta < 10 ^ (m - 1) := lt_of_lt_of_le hbeta4 (four_mul_le_pow m hm4)
  have hpchars := (Audit.A2450.prove_claim_3 p (m + 1) (by omega) (by omega)).mp hdec
  have hpm : 10 ^ m <= p := by
    simpa using hpchars.1
  have hellpos : 1 <= ell := by
    have hlenq : Audit.A2450.decLen q = Nat.log 10 q + 1 := by
      unfold Audit.A2450.decLen
      exact Nat.length_digits 10 q (by norm_num) (by omega)
    omega
  have hqchars := (Audit.A2450.prove_claim_3 q ell (by omega) hellpos).mp hqdec
  have hqell : q < 10 ^ ell := hqchars.2
  have hpowle : 10 ^ ell <= 10 ^ (m - 1) := pow_le_pow_right₀ (by norm_num) hlell
  have hqlt : q < 10 ^ (m - 1) := lt_of_lt_of_le hqell hpowle
  have hpowm : 10 ^ m = 10 ^ (m - 1) * 10 := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  have hA1 : 1 <= 10 ^ (m - 1) := by
    have h0 := pow_pos (by norm_num : (0 : Nat) < 10) (m - 1)
    omega
  have hkey : 10 ^ (m - 1) <= p - q - beta := by omega
  have hkey2 : 10 ^ (m - 1) <= p - q - (if 1 < beta then beta else 0) := by
    split_ifs with hlt
    . exact hkey
    . omega
  have h11 := Audit.A2450.prove_claim_11 p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq
  have h1m : 1 <= m := by omega
  refine ⟨?_, ?_, ?_⟩
  . exact decLen_ge_of_pow (p - q - beta) m (by omega) h1m hkey
  . exact decLen_ge_of_pow (p - q - (if 1 < beta then beta else 0)) m (by omega) h1m hkey2
  . calc m <= Audit.A2450.decLen (p - q - (if 1 < beta then beta else 0)) :=
          decLen_ge_of_pow (p - q - (if 1 < beta then beta else 0)) m (by omega) h1m hkey2
      _ = Audit.A2450.decLen (Audit.A2450.vFun f) := h11.2.2.1.symm

end Sub.S2461
