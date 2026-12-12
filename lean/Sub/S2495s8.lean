import Mathlib
import Audit.A2495
import Audit.A2495s8

set_option autoImplicit false

namespace Sub.S2495s8

theorem solution : Audit.A2495.claim_8 ↔ Audit.A2495s8.claim_1 := by
  constructor
  · intro hA m h e hmprime hm5 hhpos hhzero hhle hspec heeq
    have hfact := hA m h hmprime hm5 hhpos hhle
    obtain ⟨hnot0, hsize0⟩ := hfact
    have hnot : ¬ Audit.A2495.inCycCoset 3 m 1 e := by
      rw [heeq]
      exact hnot0
    have hsize : Audit.A2495.isCycCosetSize 3 m e m := by
      rw [heeq]
      exact hsize0
    have hmpos : 0 < m := by omega
    have hperiod : 3 ^ m * e ≡ e [MOD (3 ^ m - 1)] := hsize.2.1
    have hmin := hsize.2.2
    have hpower : ∀ q : ℕ, 3 ^ (m * q) * e ≡ e [MOD (3 ^ m - 1)] := by
      intro q
      induction q with
      | zero => simp [Nat.ModEq]
      | succ q ih =>
        show 3 ^ (m * (q + 1)) * e ≡ e [MOD (3 ^ m - 1)]
        have hEq : 3 ^ (m * (q + 1)) * e = 3 ^ (m * q) * (3 ^ m * e) := by
          rw [show m * (q + 1) = m * q + m by ring, pow_add]
          ring
        rw [hEq]
        exact (hperiod.mul_left _).trans ih
    have hred : ∀ s : ℕ, 3 ^ s * e ≡ 3 ^ (s % m) * e [MOD (3 ^ m - 1)] := by
      intro s
      have hEq : 3 ^ s * e = 3 ^ (s % m) * (3 ^ (m * (s / m)) * e) := by
        calc 3 ^ s * e = 3 ^ (m * (s / m) + s % m) * e := by rw [Nat.div_add_mod]
          _ = 3 ^ (s % m) * (3 ^ (m * (s / m)) * e) := by rw [pow_add]; ring
      rw [hEq]
      exact (hpower (s / m)).mul_left _
    have key : ∀ x y : ℕ, x ≤ y → y < m →
        (e * 3 ^ x) % (3 ^ m - 1) = (e * 3 ^ y) % (3 ^ m - 1) → x = y := by
      intro x y hxy hym hmodeq
      by_contra hne
      have hlt : x < y := lt_of_le_of_ne hxy hne
      obtain ⟨d, rfl⟩ := Nat.le.dest hxy
      have hd_pos : 0 < d := by omega
      have hd_lt : d < m := by omega
      have hmod : e * 3 ^ x ≡ e * 3 ^ (x + d) [MOD (3 ^ m - 1)] := hmodeq
      have hle : e * 3 ^ x ≤ e * 3 ^ (x + d) :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by omega) (by omega))
      have hdvd : (3 ^ m - 1) ∣ e * 3 ^ (x + d) - e * 3 ^ x :=
        (Nat.modEq_iff_dvd' hle).mp hmod
      have hle_e : e ≤ 3 ^ d * e := by
        have hle1 : (1 : ℕ) ≤ 3 ^ d := Nat.one_le_pow d 3 (by omega)
        calc e = 1 * e := (one_mul e).symm
          _ ≤ 3 ^ d * e := Nat.mul_le_mul hle1 le_rfl
      have hsum : 3 ^ x * (3 ^ d * e - e) + e * 3 ^ x = e * 3 ^ (x + d) := by
        calc 3 ^ x * (3 ^ d * e - e) + e * 3 ^ x
            = 3 ^ x * ((3 ^ d * e - e) + e) := by rw [mul_add, mul_comm (3 ^ x) e]
          _ = 3 ^ x * (3 ^ d * e) := by rw [Nat.sub_add_cancel hle_e]
          _ = e * 3 ^ (x + d) := by rw [pow_add]; ring
      have hdiff : e * 3 ^ (x + d) - e * 3 ^ x = 3 ^ x * (3 ^ d * e - e) := by omega
      rw [hdiff] at hdvd
      have hnotdvd : ¬ (3 ∣ 3 ^ m - 1) := by
        intro hdvd3
        obtain ⟨k, hk⟩ := hdvd3
        have hfac : 3 ^ m = 3 * 3 ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          rw [pow_succ]
          ring
        have hA : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
        have hk2 : 3 ^ m = 3 * k + 1 := by omega
        rw [hfac] at hk2
        omega
      have hcop3 : Nat.Coprime 3 (3 ^ m - 1) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnotdvd
      have hcopN : Nat.Coprime (3 ^ m - 1) (3 ^ x) :=
        Nat.coprime_comm.mp (hcop3.pow_left x)
      have hdvdX : (3 ^ m - 1) ∣ (3 ^ d * e - e) := hcopN.dvd_of_dvd_mul_left hdvd
      have htarget : 3 ^ d * e ≡ e [MOD (3 ^ m - 1)] := by
        have hcon := (Nat.modEq_iff_dvd' hle_e).mpr hdvdX
        exact hcon.symm
      exact hmin d hd_pos hd_lt htarget
    refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨s, hs⟩ : ∃ s : ℕ, e = (1 * 3 ^ s) % (3 ^ m - 1) := hmem
      exact hnot ⟨s, by
        show (3 ^ s * 1) % (3 ^ m - 1) = e % (3 ^ m - 1)
        rw [hs, Nat.mod_mod]
        simp⟩
    · have hbij : Function.Bijective
          (fun k : Fin m => (⟨(e * 3 ^ k.val) % (3 ^ m - 1), ⟨k.val, rfl⟩⟩ :
            ↥(Audit.A2495s8.cyclotomicCoset m e))) := by
        constructor
        · intro a b hab
          have hval : (e * 3 ^ a.val) % (3 ^ m - 1) = (e * 3 ^ b.val) % (3 ^ m - 1) :=
            congrArg Subtype.val hab
          apply Fin.ext
          rcases le_total a.val b.val with hle | hle
          · exact key a.val b.val hle b.2 hval
          · exact (key b.val a.val hle a.2 hval.symm).symm
        · intro y
          have hy : ∃ s : ℕ, y.val = (e * 3 ^ s) % (3 ^ m - 1) := y.property
          obtain ⟨s, hs⟩ := hy
          refine ⟨⟨s % m, Nat.mod_lt s hmpos⟩, ?_⟩
          apply Subtype.ext
          show (e * 3 ^ (s % m)) % (3 ^ m - 1) = y.val
          rw [hs]
          have hmod : e * 3 ^ s ≡ e * 3 ^ (s % m) [MOD (3 ^ m - 1)] := by
            rw [mul_comm e (3 ^ s), mul_comm e (3 ^ (s % m))]
            exact hred s
          exact hmod.symm
      have hcardEq := Nat.card_congr (Equiv.ofBijective _ hbij)
      rw [← hcardEq]
      simp
  · intro _
    exact Audit.A2495.prove_claim_8

end Sub.S2495s8
