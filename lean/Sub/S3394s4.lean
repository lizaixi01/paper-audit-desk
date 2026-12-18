import Mathlib
import Audit.A3394
import Audit.A3394s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3394s4

private theorem char_of_pow_card {F : Type} [Field F] [Fintype F] (m : ℕ)
    (hm : 0 < m) (hcard : Fintype.card F = (2 ^ m) ^ 2) : CharP F 2 := by
  have htwo : 2 ∣ 2 ^ m := dvd_pow_self 2 (Nat.ne_of_gt hm)
  have hmod : Fintype.card F % 2 = 0 := by
    rw [hcard, pow_two]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left htwo _)
  have hc : ringChar F = 2 := FiniteField.even_card_iff_char_two.mpr hmod
  exact hc ▸ ringChar.charP F

private theorem nonprime_iff {F : Type} [Field F] [Fintype F] [CharP F 2] (b : F) :
    b ∉ (⊥ : Subfield F) ↔ b ≠ 0 ∧ b ≠ 1 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hb : b ∈ (⊥ : Subfield F) ↔ b = 0 ∨ b = 1 := by
    rw [Subfield.mem_bot_iff_pow_eq_self F 2, pow_two]
    constructor
    · intro h
      have hz : b * (b - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
      exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp
    · rintro (rfl | rfl)
      · exact zero_mul _
      · exact one_mul _
  exact (not_congr hb).trans not_or

private theorem delta_agrees (F : Type) [Field F] [Fintype F] [e : DecidableEq F] (k q : ℕ) :
    @Audit.A3394s4.deltaF F _ _ (Classical.decEq F) (k*(q-1)) 1 =
      @Audit.A3394.deltaF F _ _ _ k q := by
  have hd : Classical.decEq F = e := Subsingleton.elim _ _
  rw [hd]
  rfl

private theorem spectrum_agrees (F : Type) [Field F] [Fintype F] [DecidableEq F] (k q : ℕ) :
    @Audit.A3394s4.cntDS F _ _ (Classical.decEq F) (k*(q-1)) =
      Audit.A3394.omegaF k q F := by
  funext i
  unfold Audit.A3394s4.cntDS Audit.A3394.omegaF
  apply congrArg Finset.card
  ext b
  rw [Finset.mem_filter, Finset.mem_filter, delta_agrees]

private theorem local_agrees (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (k q : ℕ) :
    Audit.A3394.isLocallyAPN k q F ↔
      (∀ b : F, b ≠ 0 → b ≠ 1 → @Audit.A3394s4.deltaF F _ _ (Classical.decEq F) (k*(q-1)) 1 b ≤ 2) ∧
        ∃ b : F, b ≠ 0 ∧ b ≠ 1 ∧ @Audit.A3394s4.deltaF F _ _ (Classical.decEq F) (k*(q-1)) 1 b = 2 := by
  unfold Audit.A3394.isLocallyAPN
  rw [delta_agrees]
  constructor
  · rintro ⟨hu, b, hb, hd⟩
    exact ⟨fun z h0 h1 => hu z ((nonprime_iff z).mpr ⟨h0,h1⟩), b,
      (nonprime_iff b).mp hb |>.1, (nonprime_iff b).mp hb |>.2, hd⟩
  · rintro ⟨hu,b,h0,h1,hd⟩
    exact ⟨fun z hz => hu z ((nonprime_iff z).mp hz).1 ((nonprime_iff z).mp hz).2,
      b, (nonprime_iff b).mpr ⟨h0,h1⟩, hd⟩

private theorem card_pow_form (F : Type) [Fintype F] (m : ℕ) :
    Fintype.card F = (2 ^ m) ^ 2 ↔ Fintype.card F = 2 ^ (2*m) := by
  rw [← pow_mul, Nat.mul_comm 2 m]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3394.claim_4 ↔ Audit.A3394s4.claim_1 := by
  constructor
  · intro h m k hm hk hco F _ _ hchar hc d
    classical
    haveI : CharP F 2 := hchar
    have h' := h m k hm hk hco F ((card_pow_form F m).mpr hc)
    refine ⟨(local_agrees F k (2^m)).mp h'.1, ?_⟩
    rw [spectrum_agrees]
    exact h'.2
  · intro h m k hm hk hco F _ _ _ hc
    haveI : CharP F 2 := char_of_pow_card m hm hc
    have h' := h m k hm hk hco F ‹Field F› ‹Fintype F› inferInstance ((card_pow_form F m).mp hc)
    refine ⟨(local_agrees F k (2^m)).mpr h'.1, ?_⟩
    rw [← spectrum_agrees]
    exact h'.2

end Sub.S3394s4
