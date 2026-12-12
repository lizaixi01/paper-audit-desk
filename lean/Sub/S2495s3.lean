import Mathlib
import Audit.A2495
import Audit.A2495s3

set_option autoImplicit false

namespace Sub.S2495s3

theorem solution : Audit.A2495.claim_3 ↔ Audit.A2495s3.claim_1 := by
  have key : ∀ (m e l : ℕ), 0 < m → e ≤ 3 ^ m - 2 →
      Audit.A2495.isCycCosetSize 3 m e l →
      (Audit.A2495s3.cyclotomicCoset m e).card = l := by
    intro m e l hm he hl
    have hl_dvd : l ∣ m :=
      Audit.A2495.prove_claim_2 3 m e l Nat.prime_three hm he hl
    have hl_le : l ≤ m := Nat.le_of_dvd hm hl_dvd
    rcases hl with ⟨hlpos, hlmod, hlmin⟩
    have hmul_pow : ∀ q : ℕ, 3 ^ (l * q) * e ≡ e [MOD (3 ^ m - 1)] := by
      intro q
      induction q with
      | zero => simp [Nat.ModEq]
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, mul_assoc]
        calc 3 ^ (l * q) * (3 ^ l * e) ≡ 3 ^ (l * q) * e [MOD (3 ^ m - 1)] :=
            hlmod.mul_left _
          _ ≡ e [MOD (3 ^ m - 1)] := ih
    have hper : ∀ s : ℕ, e * 3 ^ s ≡ e * 3 ^ (s % l) [MOD (3 ^ m - 1)] := by
      intro s
      have hq := hmul_pow (s / l)
      have hmul := hq.mul_left (3 ^ (s % l))
      have hsum : s % l + l * (s / l) = s := Nat.mod_add_div s l
      have heq1 : 3 ^ (s % l) * (3 ^ (l * (s / l)) * e) = e * 3 ^ s := by
        calc 3 ^ (s % l) * (3 ^ (l * (s / l)) * e)
            = (3 ^ (s % l) * 3 ^ (l * (s / l))) * e := by ring
          _ = 3 ^ s * e := by rw [← pow_add, hsum]
          _ = e * 3 ^ s := by ring
      have heq2 : 3 ^ (s % l) * e = e * 3 ^ (s % l) := by ring
      rw [heq1, heq2] at hmul
      exact hmul
    have hcop3 : Nat.Coprime (3 ^ m - 1) 3 := by
      have hcop3' : Nat.Coprime 3 (3 ^ m - 1) := by
        apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
        intro hdvd
        have hdvd3 : 3 ∣ 3 ^ m := dvd_pow_self 3 (show m ≠ 0 by omega)
        have hge1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
        obtain ⟨a, ha⟩ := hdvd3
        obtain ⟨b, hb⟩ := hdvd
        omega
      exact hcop3'.symm
    have hcop : ∀ a : ℕ, Nat.Coprime (3 ^ m - 1) (3 ^ a) :=
      fun a => hcop3.pow_right a
    have inj_aux : ∀ {a b : ℕ}, a < b → b < l →
        (e * 3 ^ a) % (3 ^ m - 1) = (e * 3 ^ b) % (3 ^ m - 1) → False := by
      intro a b hab hb_lt hab_eq
      set d := b - a with hd_def
      have hd_pos : 0 < d := by omega
      have hd_lt : d < l := by omega
      have hb_eq : b = a + d := by omega
      have hmodeq : e * 3 ^ a ≡ e * 3 ^ b [MOD (3 ^ m - 1)] := hab_eq
      have hle_exp : e * 3 ^ a ≤ e * 3 ^ b := by
        gcongr <;> omega
      have hdvd_diff : (3 ^ m - 1) ∣ e * 3 ^ b - e * 3 ^ a :=
        (Nat.modEq_iff_dvd' hle_exp).mp hmodeq
      have hfactor : e * 3 ^ b - e * 3 ^ a = 3 ^ a * (3 ^ d * e - e) := by
        have hX : e * 3 ^ b = 3 ^ a * (3 ^ d * e) := by
          rw [hb_eq, pow_add]; ring
        have hY : e * 3 ^ a = 3 ^ a * e := by ring
        rw [hX, hY, mul_tsub]
      have hdvd : (3 ^ m - 1) ∣ 3 ^ d * e - e := by
        rw [hfactor] at hdvd_diff
        exact (hcop a).dvd_of_dvd_mul_left hdvd_diff
      have hle_e : e ≤ 3 ^ d * e := by
        calc e = 1 * e := by ring
          _ ≤ 3 ^ d * e := Nat.mul_le_mul (Nat.one_le_pow d 3 (by norm_num)) le_rfl
      have hd_mod : 3 ^ d * e ≡ e [MOD (3 ^ m - 1)] :=
        ((Nat.modEq_iff_dvd' hle_e).mpr hdvd).symm
      exact hlmin d hd_pos hd_lt hd_mod
    have hinj : Set.InjOn (fun s : ℕ => (e * 3 ^ s) % (3 ^ m - 1))
        (↑(Finset.range l)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact (inj_aux hlt hb hab).elim
      · exact heq
      · exact (inj_aux hgt ha hab.symm).elim
    have hpow_bound : ∀ t : ℕ, t < 3 ^ t := by
      intro t
      induction t with
      | zero => norm_num
      | succ t ih =>
        have h1 : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by norm_num)
        calc t + 1 < 3 ^ t + 1 := by omega
          _ ≤ 3 ^ t + 3 ^ t := by omega
          _ ≤ 3 * 3 ^ t := by omega
          _ = 3 ^ (t + 1) := by rw [pow_succ]; ring
    have himage : Audit.A2495s3.cyclotomicCoset m e =
        (Finset.range l).image (fun s : ℕ => (e * 3 ^ s) % (3 ^ m - 1)) := by
      ext x
      simp only [Audit.A2495s3.cyclotomicCoset, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨s, _hs, rfl⟩
        refine ⟨s % l, Nat.mod_lt s hlpos, ?_⟩
        exact (hper s).symm
      · rintro ⟨s, hs, rfl⟩
        refine ⟨s, ?_, rfl⟩
        have hm_le : m ≤ 3 ^ m - 1 := by
          have hlt := hpow_bound m
          have hge : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
          omega
        omega
    rw [himage, Finset.card_image_of_injOn hinj, Finset.card_range]
  constructor
  · intro h3
    have h3' : ∀ (m e l : ℕ), 0 < m → e ≤ 3 ^ m - 2 →
        Nat.gcd e (3 ^ m - 1) = 2 →
        Audit.A2495.isCycCosetSize 3 m e l → l = m := h3
    intro m e hm he hgcd
    have hge1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
    have hge3 : 3 ≤ 3 ^ m := by
      have h : 3 ^ 1 ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hm
      simpa using h
    have hmod_m : 3 ^ m * e ≡ e [MOD (3 ^ m - 1)] := by
      have h1mod : 1 ≡ 3 ^ m [MOD (3 ^ m - 1)] :=
        (Nat.modEq_iff_dvd' hge1).mpr dvd_rfl
      have h2mod := h1mod.mul_right e
      simpa using h2mod.symm
    have hex : ∃ l : ℕ, 0 < l ∧ 3 ^ l * e ≡ e [MOD (3 ^ m - 1)] := ⟨m, hm, hmod_m⟩
    have hl0 : Audit.A2495.isCycCosetSize 3 m e (Nat.find hex) := by
      refine ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
      intro k hk1 hk2 hkmod
      exact Nat.find_min hex hk2 ⟨hk1, hkmod⟩
    have hl0_eq : Nat.find hex = m := h3' m e (Nat.find hex) hm he hgcd hl0
    rw [key m e (Nat.find hex) hm he hl0, hl0_eq]
  · intro h1
    intro m e l hm he hgcd hl
    have hcard := h1 m e hm he hgcd
    have hkey := key m e l hm he hl
    rw [hkey] at hcard
    exact hcard

end Sub.S2495s3
