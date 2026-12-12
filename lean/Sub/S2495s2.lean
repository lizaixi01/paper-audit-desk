import Mathlib
import Audit.A2495
import Audit.A2495s2

set_option autoImplicit false

namespace Sub.S2495s2

theorem solution : Audit.A2495.claim_2 ↔ Audit.A2495s2.claim_1 := by
  have key : ∀ (p m i l : ℕ), Nat.Prime p → 0 < m → i ≤ p ^ m - 2 →
      Audit.A2495.isCycCosetSize p m i l → Audit.A2495s2.ellSize p m i = l := by
    intro p m i l hp hm hi hl
    rcases hl with ⟨hlpos, hlmod, hlmin⟩
    have hppos : 0 < p := hp.pos
    have hpm_ge : 1 ≤ p ^ m := Nat.one_le_pow m p hppos
    have h1mod : p ^ m ≡ 1 [MOD p ^ m - 1] := by
      exact ((Nat.modEq_iff_dvd' hpm_ge).mpr (dvd_refl (p ^ m - 1))).symm
    have hl_dvd_m : l ∣ m :=
      Audit.A2495.prove_claim_2 p m i l hp hm hi ⟨hlpos, hlmod, hlmin⟩
    have hl_le_m : l ≤ m := Nat.le_of_dvd hm hl_dvd_m
    have hmpow : m ≤ p ^ m := by
      calc m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
        _ ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
    have hperiod : ∀ r q : ℕ, p ^ (r + l * q) * i ≡ p ^ r * i [MOD p ^ m - 1] := by
      intro r q
      induction q with
      | zero => simp [Nat.ModEq]
      | succ q ih =>
        have hexp : r + l * (q + 1) = (r + l * q) + l := by ring
        rw [hexp, pow_add]
        have e1 : p ^ (r + l * q) * p ^ l * i = p ^ l * (p ^ (r + l * q) * i) := by ring
        have e2 : p ^ l * (p ^ r * i) = p ^ l * i * p ^ r := by ring
        have e3 : p ^ r * i = i * p ^ r := by ring
        have h2 : p ^ l * (p ^ r * i) ≡ p ^ r * i [MOD p ^ m - 1] := by
          rw [e2, e3]
          exact hlmod.mul_right _
        rw [e1]
        exact (ih.mul_left _).trans h2
    have hf_eq : ∀ s : ℕ, (i * p ^ s) % (p ^ m - 1) = (i * p ^ (s % l)) % (p ^ m - 1) := by
      intro s
      have h := hperiod (s % l) (s / l)
      rw [Nat.mod_add_div] at h
      have h2 : i * p ^ s ≡ i * p ^ (s % l) [MOD p ^ m - 1] := by
        have e1 : i * p ^ s = p ^ s * i := by ring
        have e2 : i * p ^ (s % l) = p ^ (s % l) * i := by ring
        rw [e1, e2]
        exact h
      exact h2
    have hcancel : ∀ s t : ℕ, s < t →
        (i * p ^ s) % (p ^ m - 1) = (i * p ^ t) % (p ^ m - 1) →
        p ^ (t - s) * i ≡ i [MOD p ^ m - 1] := by
      intro s t hst hfeq
      have hmodeq : i * p ^ s ≡ i * p ^ t [MOD p ^ m - 1] := hfeq
      have hsm : s * (m - 1) + s = m * s := by
        have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
        calc s * (m - 1) + s = s * ((m - 1) + 1) := by ring
          _ = s * m := by rw [hm1]
          _ = m * s := by ring
      have hexpR : s * (m - 1) + t = (t - s) + m * s := by omega
      have eL : p ^ (s * (m - 1)) * (i * p ^ s) = (p ^ m) ^ s * i := by
        calc p ^ (s * (m - 1)) * (i * p ^ s) = i * p ^ (s * (m - 1) + s) := by
              rw [pow_add]; ring
          _ = i * p ^ (m * s) := by rw [hsm]
          _ = i * (p ^ m) ^ s := by rw [pow_mul]
          _ = (p ^ m) ^ s * i := by ring
      have eR : p ^ (s * (m - 1)) * (i * p ^ t) = p ^ (t - s) * (p ^ m) ^ s * i := by
        calc p ^ (s * (m - 1)) * (i * p ^ t) = i * p ^ (s * (m - 1) + t) := by
              rw [pow_add]; ring
          _ = i * p ^ ((t - s) + m * s) := by rw [hexpR]
          _ = i * (p ^ (t - s) * (p ^ m) ^ s) := by rw [pow_add, pow_mul]
          _ = p ^ (t - s) * (p ^ m) ^ s * i := by ring
      have hpowmod : (p ^ m) ^ s ≡ 1 [MOD p ^ m - 1] := by
        have h := h1mod.pow s
        simpa using h
      have hLmod : (p ^ m) ^ s * i ≡ i [MOD p ^ m - 1] := by
        simpa using hpowmod.mul_right i
      have hRmod : p ^ (t - s) * (p ^ m) ^ s * i ≡ p ^ (t - s) * i [MOD p ^ m - 1] := by
        have h := hpowmod.mul_right (p ^ (t - s) * i)
        have e : p ^ (t - s) * (p ^ m) ^ s * i = (p ^ m) ^ s * (p ^ (t - s) * i) := by ring
        rw [e]
        simpa using h
      have hmul := hmodeq.mul_left (p ^ (s * (m - 1)))
      rw [eL, eR] at hmul
      exact hRmod.symm.trans (hmul.symm.trans hLmod)
    have hinj : Set.InjOn (fun s : ℕ => (i * p ^ s) % (p ^ m - 1)) ↑(Finset.range l) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      dsimp only at hab
      rcases lt_trichotomy a b with h | h | h
      · exfalso
        exact hlmin (b - a) (by omega) (by omega) (hcancel a b h hab)
      · exact h
      · exfalso
        exact hlmin (a - b) (by omega) (by omega) (hcancel b a h hab.symm)
    have hset : Finset.image (fun s : ℕ => (i * p ^ s) % (p ^ m - 1)) (Finset.range (p ^ m)) =
        Finset.image (fun s : ℕ => (i * p ^ s) % (p ^ m - 1)) (Finset.range l) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s % l, Nat.mod_lt s hlpos, (hf_eq s).symm⟩
      · rintro ⟨s, hs, rfl⟩
        refine ⟨s, ?_, rfl⟩
        exact lt_of_lt_of_le hs (le_trans hl_le_m hmpow)
    unfold Audit.A2495s2.ellSize Audit.A2495s2.cyclotomicCoset
    rw [hset, Finset.card_image_of_injOn hinj, Finset.card_range]
  constructor
  · intro _
    intro p m j hp hm hj0 hjle
    have hppos : 0 < p := hp.pos
    have hpm2 : 2 ≤ p ^ m := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ p ^ 1 := Nat.pow_le_pow_left hp.two_le 1
        _ ≤ p ^ m := Nat.pow_le_pow_right hppos hm
    have hpcast : ((p ^ m : ℕ) : ℤ) = (p : ℤ) ^ m := by norm_cast
    have hj_nat : j.toNat ≤ p ^ m - 2 := by omega
    have hper_m : p ^ m * j.toNat ≡ j.toNat [MOD p ^ m - 1] := by
      have h1 : p ^ m ≡ 1 [MOD p ^ m - 1] := by
        have hge : 1 ≤ p ^ m := Nat.one_le_pow m p hppos
        exact ((Nat.modEq_iff_dvd' hge).mpr (dvd_refl (p ^ m - 1))).symm
      simpa using h1.mul_right j.toNat
    have hex0 : ∃ l : ℕ, 0 < l ∧ p ^ l * j.toNat ≡ j.toNat [MOD p ^ m - 1] :=
      ⟨m, hm, hper_m⟩
    have hex : ∃ l : ℕ, Audit.A2495.isCycCosetSize p m j.toNat l := by
      classical
      refine ⟨Nat.find hex0, (Nat.find_spec hex0).1, (Nat.find_spec hex0).2, ?_⟩
      intro k hkpos hklt hkmod
      exact Nat.find_min hex0 hklt ⟨hkpos, hkmod⟩
    obtain ⟨l0, hl0⟩ := hex
    have hell := key p m j.toNat l0 hp hm hj_nat hl0
    rw [hell]
    exact Audit.A2495.prove_claim_2 p m j.toNat l0 hp hm hj_nat hl0
  · intro _ p m i l hp hm hi hl
    exact Audit.A2495.prove_claim_2 p m i l hp hm hi hl

end Sub.S2495s2
