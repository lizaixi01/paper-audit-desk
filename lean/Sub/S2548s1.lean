import Mathlib
import Audit.A2548
import Audit.A2548s1

set_option autoImplicit false

namespace Sub.S2548s1

theorem solution : Audit.A2548.claim_1 ↔ Audit.A2548s1.claim_1 := by
  have heu_eq_ebit : ∀ (p : ℕ), 0 < p → ∀ u : ℕ,
      Audit.A2548s1.eu p u = Audit.A2548.ebit p u := by
    intro p hp u
    have hqeq : Audit.A2548.eulerQ (2 * p) u =
        Audit.A2548s1.qm (2 * p) u := rfl
    have hp2 : (0 : ℚ) < ((2 * p : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < 2 * p by omega)
    have hiff : (Audit.A2548s1.qm (2 * p) u : ℚ) / ((2 * p : ℕ) : ℚ) < 1 / 2 ↔
        Audit.A2548s1.qm (2 * p) u < p := by
      rw [div_lt_iff₀ hp2]
      constructor
      · intro h
        have h2 : (Audit.A2548s1.qm (2 * p) u : ℚ) < (p : ℚ) := by
          push_cast at h
          linarith
        exact_mod_cast h2
      · intro h
        have h2 : (Audit.A2548s1.qm (2 * p) u : ℚ) < (p : ℚ) := by
          exact_mod_cast h
        push_cast
        linarith
    unfold Audit.A2548s1.eu Audit.A2548.ebit
    rw [hqeq]
    by_cases hlt : Audit.A2548s1.qm (2 * p) u < p
    · rw [if_pos (hiff.mpr hlt),
        if_neg (show ¬ p ≤ Audit.A2548s1.qm (2 * p) u by omega)]
    · rw [if_neg (fun hr => hlt (hiff.mp hr)),
        if_pos (show p ≤ Audit.A2548s1.qm (2 * p) u by omega)]
  have hq3 : ∀ u : ℕ, Audit.A2548s1.qm (2 * 3) (u + 2 * 3 ^ 2) =
      Audit.A2548s1.qm (2 * 3) u := by
    intro u
    have htot : Nat.totient (2 * 3) = 2 := by
      have h1 : Nat.totient (2 * 3) = Nat.totient 3 :=
        Nat.totient_two_mul_of_odd ⟨1, rfl⟩
      have h2 : Nat.totient 3 = 3 - 1 :=
        Nat.totient_prime (by norm_num)
      omega
    have hcop_iff : Nat.Coprime (2 * 3) (u + 2 * 3 ^ 2) ↔
        Nat.Coprime (2 * 3) u :=
      Audit.A2548.aux_coprime_shift (p := 3) (u := u) 3
    have hrepr : ∀ v : ℕ, Nat.Coprime (2 * 3) v →
        v ^ 2 = 1 + (2 * 3) * ((v ^ 2 - 1) / (2 * 3)) := by
      intro v hv
      have hvpos : 0 < v :=
        Audit.A2548.aux_coprime_pos (m := 2 * 3) (u := v) (by norm_num) hv
      have h1le : 1 ≤ v ^ 2 := Nat.one_le_pow 2 v hvpos
      have hmodeq : v ^ 2 ≡ 1 [MOD 2 * 3] := by
        have h := Nat.ModEq.pow_totient hv.symm
        rw [htot] at h
        exact h
      have hdvd : (2 * 3) ∣ v ^ 2 - 1 :=
        (Nat.modEq_iff_dvd' h1le).mp hmodeq.symm
      have hmul : (2 * 3) * ((v ^ 2 - 1) / (2 * 3)) = v ^ 2 - 1 :=
        Nat.mul_div_cancel' hdvd
      omega
    by_cases hu : Nat.Coprime (2 * 3) u
    · have hu' : Nat.Coprime (2 * 3) (u + 2 * 3 ^ 2) := hcop_iff.mpr hu
      have hpow : (u + 2 * 3 ^ 2) ^ 2 ≡ u ^ 2 [MOD (2 * 3) * (2 * 3)] := by
        show ((u + 2 * 3 ^ 2) ^ 2) % ((2 * 3) * (2 * 3)) =
          (u ^ 2) % ((2 * 3) * (2 * 3))
        have e : (u + 2 * 3 ^ 2) ^ 2 =
            u ^ 2 + ((2 * 3) * (2 * 3)) * (u + 9) := by ring
        rw [e, Nat.add_mul_mod_self_left]
      have hres := Audit.A2548.aux_modEq_div_cancel (m := 2 * 3)
        (A := (((u + 2 * 3 ^ 2) ^ 2 - 1) / (2 * 3)))
        (B := ((u ^ 2 - 1) / (2 * 3))) (by norm_num)
        (hrepr (u + 2 * 3 ^ 2) hu') (hrepr u hu) hpow
      unfold Audit.A2548s1.qm
      rw [if_pos hu', if_pos hu, htot]
      exact hres
    · have hu' : ¬ Nat.Coprime (2 * 3) (u + 2 * 3 ^ 2) :=
        fun h => hu (hcop_iff.mp h)
      unfold Audit.A2548s1.qm
      rw [if_neg hu', if_neg hu]
  constructor
  · intro hA
    have hA' : ∀ p : ℕ, Nat.Prime p → 3 < p → ∀ u : ℕ,
        Audit.A2548.ebit p (u + 2 * p ^ 2) = Audit.A2548.ebit p u := hA
    refine ⟨?_, ?_⟩
    · intro m u hm
      refine ⟨?_, ?_, ?_⟩
      · intro hc
        unfold Audit.A2548s1.qm
        rw [if_pos hc]
      · intro hc
        unfold Audit.A2548s1.qm
        rw [if_neg hc]
      · unfold Audit.A2548s1.qm
        by_cases hc : Nat.Coprime m u
        · rw [if_pos hc]
          exact Nat.mod_lt _ (by omega)
        · rw [if_neg hc]
          omega
    · intro p hp hpodd u
      refine ⟨?_, ?_, ?_⟩
      · intro h
        unfold Audit.A2548s1.eu
        rw [if_pos h.2]
      · intro h
        unfold Audit.A2548s1.eu
        rw [if_neg (not_lt.mpr h.1)]
      · by_cases hp3 : p = 3
        · subst hp3
          unfold Audit.A2548s1.eu
          rw [hq3 u]
        · have hpgt : 3 < p := by
            obtain ⟨k, hk⟩ := hpodd
            have h2 := hp.two_le
            omega
          rw [heu_eq_ebit p hp.pos (u + 2 * p ^ 2),
            heu_eq_ebit p hp.pos u]
          exact hA' p hp hpgt u
  · intro hS
    obtain ⟨hS1, hS2⟩ := hS
    show ∀ p : ℕ, Nat.Prime p → 3 < p → ∀ u : ℕ,
      Audit.A2548.ebit p (u + 2 * p ^ 2) = Audit.A2548.ebit p u
    intro p hp h3 u
    have hpodd : Odd p := hp.odd_of_ne_two (by omega)
    have hper := (hS2 p hp hpodd u).2.2
    rw [← heu_eq_ebit p hp.pos (u + 2 * p ^ 2),
      ← heu_eq_ebit p hp.pos u]
    exact hper

end Sub.S2548s1
