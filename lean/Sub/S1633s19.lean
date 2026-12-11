import Mathlib
import Audit.A1633
import Audit.A1633s19

set_option autoImplicit false

namespace Sub.S1633s19

theorem solution : Audit.A1633.claim_19 ↔ Audit.A1633s19.claim_1 := by
  have hquad : ∀ (K : Type) [Field K] (x : K),
      Audit.A1633.quadChar x = Audit.A1633s19.quadChar K x := by
    intro K _ x
    classical
    unfold Audit.A1633.quadChar Audit.A1633s19.quadChar
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hs : IsSquare x
      · simp [hx, hs]
      · simp [hx, hs]
  have hT1 : ∀ (K : Type) [Field K] [Fintype K] (u : K),
      Audit.A1633.countT1 u = Audit.A1633s19.T1count K u := by
    intro K _ _ u
    classical
    unfold Audit.A1633.countT1 Audit.A1633s19.T1count
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] <;> congr 1 <;> ext z <;> simp [hquad]
  have hT2 : ∀ (K : Type) [Field K] [Fintype K] (u : K),
      Audit.A1633.countT2 u = Audit.A1633s19.T2count K u := by
    intro K _ _ u
    classical
    unfold Audit.A1633.countT2 Audit.A1633s19.T2count
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] <;> congr 1 <;> ext z <;> simp [hquad]
  have hG0 : ∀ (K : Type) [Field K] [Fintype K] (u : K),
      Audit.A1633.gamma0 u = Audit.A1633s19.Gamma0count K u := by
    intro K _ _ u
    unfold Audit.A1633.gamma0 Audit.A1633s19.Gamma0count
    apply Finset.sum_congr rfl <;> intro x hx <;> rw [hquad]
  have hG1 : ∀ (K : Type) [Field K] [Fintype K] (u : K),
      Audit.A1633.gamma1 u = Audit.A1633s19.Gamma1count K u := by
    intro K _ _ u
    unfold Audit.A1633.gamma1 Audit.A1633s19.Gamma1count
    apply Finset.sum_congr rfl <;> intro x hx <;> rw [hquad]
  have hG2 : ∀ (K : Type) [Field K] [Fintype K] (u : K),
      Audit.A1633.gamma2 u = Audit.A1633s19.Gamma2count K u := by
    intro K _ _ u
    unfold Audit.A1633.gamma2 Audit.A1633s19.Gamma2count
    apply Finset.sum_congr rfl <;> intro x hx <;> rw [hquad]
  have hmem : ∀ (K : Type) [Field K] [Fintype K] (u : K),
      u ∈ Audit.A1633.setU1 K ↔
        Audit.A1633s19.quadChar K (u + 1) = Audit.A1633s19.quadChar K (u - 1) := by
    intro K _ _ u
    simp [Audit.A1633.setU1, hquad]
  constructor
  · intro h19 p n K _ _ hp _hoddp _hpmod _hoddn hn hpnmod hge _hchar hcard u hu
    have hmemu : u ∈ Audit.A1633.setU1 K := (hmem K u).mpr hu
    obtain ⟨hc, hf⟩ := h19 K p n hp hn hcard hpnmod hge u hmemu
    constructor
    · rwa [hT1 K (-u), hT2 K u] at hc
    · rwa [← hT1 K u, ← hG0 K u, ← hG1 K u, ← hG2 K u]
  · intro h1 K _ _ p n hp hn hcard hpnmod hge u hu
    have hqB : Audit.A1633s19.quadChar K (u + 1) = Audit.A1633s19.quadChar K (u - 1) :=
      (hmem K u).mp hu
    have hoddP : Odd p := by
      by_contra hnot
      have hev : Even p := Nat.not_odd_iff_even.mp hnot
      obtain ⟨k, hk⟩ := hev
      have hp2 : p % 2 = 0 := by omega
      have hmod2 : (p ^ n) % 2 = 0 := by
        simp [Nat.pow_mod, hp2, zero_pow hn.ne']
      omega
    have hpmod : p % 4 = 3 := by
      obtain ⟨k, hk⟩ := hoddP
      have hor : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hor with h1p | h3p
      · exfalso
        have hmod1 : (p ^ n) % 4 = 1 := by simp [Nat.pow_mod, h1p]
        omega
      · exact h3p
    have hoddN : Odd n := by
      by_contra hnot
      have hev : Even n := Nat.not_odd_iff_even.mp hnot
      obtain ⟨k, hk⟩ := hev
      have h9 : (3 : ℕ) ^ n = 9 ^ k := by
        calc (3 : ℕ) ^ n = 3 ^ (k + k) := by rw [hk]
          _ = 3 ^ k * 3 ^ k := by rw [pow_add]
          _ = (3 * 3) ^ k := by rw [mul_pow]
          _ = 9 ^ k := by norm_num
      have h3n : (3 ^ n) % 4 = 1 := by
        rw [h9]
        simp [Nat.pow_mod]
      have hmod1 : (p ^ n) % 4 = 1 := by
        have e : (p ^ n) % 4 = (3 ^ n) % 4 := by
          rw [Nat.pow_mod, hpmod]
        rw [e]
        exact h3n
      omega
    have hcardcast : ((Fintype.card K : ℕ) : K) = 0 := by
      have hdvdcard : addOrderOf (1 : K) ∣ Fintype.card K := addOrderOf_dvd_card
      have hsmul : Fintype.card K • (1 : K) = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvdcard
      rwa [nsmul_eq_mul, mul_one] at hsmul
    have hppowcast : (p : K) ^ n = 0 := by
      have hcast := hcardcast
      rw [hcard] at hcast
      push_cast at hcast
      exact hcast
    have hpcast : (p : K) = 0 :=
      (pow_eq_zero_iff hn.ne').mp hppowcast
    have hdvd : addOrderOf (1 : K) ∣ p := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, mul_one]
      exact hpcast
    have hord : addOrderOf (1 : K) = p := by
      rcases (Nat.dvd_prime hp).mp hdvd with hone | hpeq
      · exfalso
        have hdvd1 : addOrderOf (1 : K) ∣ 1 := by
          simp [hone]
        have hsmul1 : (1 : ℕ) • (1 : K) = 0 :=
          addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd1
        have hone0 : (1 : K) = 0 := by simpa using hsmul1
        exact one_ne_zero hone0
      · exact hpeq
    have hchar : CharP K p := by
      refine ⟨fun a => ?_⟩
      constructor
      · intro ha
        have hsmul : a • (1 : K) = 0 := by
          rw [nsmul_eq_mul, mul_one]
          exact ha
        have hdvd2 : addOrderOf (1 : K) ∣ a :=
          addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsmul
        rwa [hord] at hdvd2
      · intro hdvd2
        obtain ⟨c, rfl⟩ := hdvd2
        simp [hpcast]
    obtain ⟨hc, hf⟩ := h1 p n K hp hoddP hpmod hoddN hn hpnmod hge hchar hcard u hqB
    constructor
    · rwa [← hT1 K (-u), ← hT2 K u] at hc
    · rwa [← hT1 K u, ← hG0 K u, ← hG1 K u, ← hG2 K u] at hf

end Sub.S1633s19
