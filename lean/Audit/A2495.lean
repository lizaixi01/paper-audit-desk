import Mathlib

set_option autoImplicit false

namespace Audit.A2495

def isCycCosetSize (p m i l : ℕ) : Prop :=
  0 < l ∧ p ^ l * i ≡ i [MOD (p ^ m - 1)] ∧
    ∀ k : ℕ, 0 < k → k < l → ¬ (p ^ k * i ≡ i [MOD (p ^ m - 1)])

def inCycCoset (p m i j : ℕ) : Prop :=
  ∃ s : ℕ, p ^ s * i ≡ j [MOD (p ^ m - 1)]

def inTernaryCode {F : Type} [Field F] (α : Fˣ) (e : ℤ) {n : ℕ} (c : Fin n → ZMod 3) : Prop :=
  (∑ j : Fin n, ((c j).val : F) * (α : F) ^ j.1 = 0) ∧
    (∑ j : Fin n, ((c j).val : F) * ((α ^ e : Fˣ) : F) ^ j.1 = 0)

def hammingWeight {n : ℕ} (c : Fin n → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => c j ≠ 0)).card

def hasMinDistFour {F : Type} [Field F] (α : Fˣ) (e : ℤ) (m : ℕ) : Prop :=
  (∀ c : Fin (3 ^ m - 1) → ZMod 3, inTernaryCode α e c → c ≠ 0 → 4 ≤ hammingWeight c) ∧
    (∃ c : Fin (3 ^ m - 1) → ZMod 3, inTernaryCode α e c ∧ c ≠ 0 ∧ hammingWeight c = 4)

def claim_1 : Prop :=
  ∀ (p k l : ℕ), Nat.Prime p → 0 < k → 0 < l →
    ∀ (f : Polynomial (ZMod p)), Irreducible f → f.natDegree = l →
      ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F], Fintype.card F = p ^ k →
        ∃ (s : Multiset (Polynomial F)),
          s.card = Nat.gcd k l ∧
          (∀ g ∈ s, Irreducible g ∧ g.natDegree = l / Nat.gcd k l) ∧
          Associated (f.map (algebraMap (ZMod p) F)) s.prod

def claim_2 : Prop :=
  ∀ (p m i l : ℕ), Nat.Prime p → 0 < m → i ≤ p ^ m - 2 →
    isCycCosetSize p m i l → l ∣ m

def claim_3 : Prop :=
  ∀ (m e l : ℕ), 0 < m → e ≤ 3 ^ m - 2 → Nat.gcd e (3 ^ m - 1) = 2 →
    isCycCosetSize 3 m e l → l = m

def claim_4 : Prop :=
  ∀ (p s n : ℕ), Nat.Prime p → 0 < s → 0 < n → Nat.gcd (p ^ s - 1) n = 1 →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = p ^ s →
      ∀ (t : F), t ≠ 0 → ∃ (β : F), β ≠ 0 ∧ t = β ^ n

def claim_5 : Prop :=
  ∀ (m e : ℕ), 0 < m → 1 ≤ e → e ≤ 3 ^ m - 1 →
    ¬ inCycCoset 3 m 1 e → isCycCosetSize 3 m e m →
      ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 3 ^ m →
        ∀ (α : Fˣ), (∀ u : Fˣ, u ∈ Subgroup.zpowers α) →
          (hasMinDistFour α (e : ℤ) m ↔
            (Even e ∧
              (∀ x : F, (x + 1) ^ e + x ^ e + 1 = 0 ↔ x = 1) ∧
              (∀ x : F, (x + 1) ^ e - x ^ e - 1 = 0 ↔ x = 0)))

def claim_6 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 3 ^ 5 →
    letI : DecidableEq F := Classical.decEq F
    (Finset.univ.filter (fun x : F => (x + 1) ^ 122 + x ^ 122 + 1 = 0)).card = 122

def claim_7 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 3 ^ 7 →
    letI : DecidableEq F := Classical.decEq F
    (Finset.univ.filter (fun x : F => (x + 1) ^ 1094 + x ^ 1094 + 1 = 0)).card = 1094

def claim_8 : Prop :=
  ∀ (m h : ℕ), Nat.Prime m → 5 ≤ m → 0 < h → h ≤ m - 1 →
    let e := (3 ^ (m - 1) - 1) / 2 + 3 ^ h + 1
    ¬ inCycCoset 3 m 1 e ∧ isCycCosetSize 3 m e m

def claim_9 : Prop :=
  ∀ (m h : ℕ), Nat.Prime m → 5 ≤ m → h ≤ m - 1 →
    ((m ≠ 5 ∧ 2 * h = m + 3) ∨ (2 * h = m - 3) ∨ (m % 3 = 2 ∧ 3 * h = m + 1)) →
      let e := (3 ^ (m - 1) - 1) / 2 + 3 ^ h + 1
      ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 3 ^ m →
        ∀ (x : F), x ≠ 0 → x ≠ 1 → x ≠ -1 →
          (x + 1) ^ (6 * e) ≠ x ^ (6 * e) + 1 - x ^ (3 * e)

def claim_10 : Prop :=
  ∀ (m h : ℕ), Nat.Prime m → 5 ≤ m → h ≤ m - 1 →
    ((m ≠ 5 ∧ 2 * h = m + 3) ∨ (2 * h = m - 3) ∨ (m % 3 = 2 ∧ 3 * h = m + 1)) →
      let e := (3 ^ (m - 1) - 1) / 2 + 3 ^ h + 1
      ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 3 ^ m →
        ∀ (α : Fˣ), (∀ u : Fˣ, u ∈ Subgroup.zpowers α) →
          hasMinDistFour α (e : ℤ) m

def claim_11 : Prop :=
  ∀ (m : ℕ), Odd m → 0 < m →
    let e : ℤ := ((3 ^ m - 1) / 2 : ℕ) - 3
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 3 ^ m →
      ∀ (α : Fˣ), (∀ u : Fˣ, u ∈ Subgroup.zpowers α) →
        hasMinDistFour α e m

def claim_12 : Prop :=
  ∀ (m : ℕ), ¬ (5 ∣ m) → Nat.gcd 11 (3 ^ m - 1) = 1

def claim_13 : Prop :=
  ∀ (m : ℕ), 0 < m → ¬ (5 ∣ m) →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 3 ^ m →
      (∀ t : F, t ≠ 0 → ∃ β : F, β ≠ 0 ∧ t = β ^ 11) ∧
      (∀ t : F, t ≠ 0 → t ≠ -1 → ∃ θ β : F, t + 1 = θ ^ 11 ∧ t = β ^ 11 ∧ θ ^ 11 = β ^ 11 + 1)

def claim_14 : Prop :=
  ∀ (m e : ℕ), Odd m → 7 ≤ m → ¬ (9 ∣ m) → ¬ (5 ∣ m) →
    1 ≤ e → e ≤ 3 ^ m - 2 → 11 * e ≡ 2 [MOD (3 ^ m - 1)] →
      ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 3 ^ m →
        ∀ (α : Fˣ), (∀ u : Fˣ, u ∈ Subgroup.zpowers α) →
          hasMinDistFour α (e : ℤ) m

private theorem charP_three_of_card_three_pow {F : Type} [Field F] [Fintype F] {m : ℕ}
    (_hm : 0 < m) (hcard : Fintype.card F = 3 ^ m) : CharP F 3 := by
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  have hdvd : ringChar F ∣ 3 ^ m := by
    rw [← hcard, hn]
    exact dvd_pow_self _ (PNat.ne_zero n)
  have h3 : ringChar F ∣ 3 := hp.dvd_of_dvd_pow hdvd
  have heq : ringChar F = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
  rw [← heq]
  exact this

private theorem mod_pow_mul_step {p n i l : ℕ} (h : p ^ l * i ≡ i [MOD n]) (q : ℕ) :
    p ^ (l * q) * i ≡ i [MOD n] := by
  induction q with
  | zero => simp [Nat.ModEq]
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, mul_assoc]
    calc p ^ (l * q) * (p ^ l * i) ≡ p ^ (l * q) * i [MOD n] := h.mul_left _
      _ ≡ i [MOD n] := ih

theorem prove_claim_2 : claim_2 := by
  intro p m i l hp hm _ hl
  rcases hl with ⟨hl_pos, hl_mod, hl_min⟩
  set n := p ^ m - 1
  have hpm_mod : p ^ m * i ≡ i [MOD n] := by
    have h1 : p ^ m ≡ 1 [MOD n] := by
      have hge : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
      have : p ^ m = n + 1 := by omega
      rw [this, Nat.ModEq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
    simpa using h1.mul_right i
  set r := m % l
  set q := m / l
  have hdiv : l * q + r = m := Nat.div_add_mod m l
  have hr_lt : r < l := Nat.mod_lt m hl_pos
  have hr_mod : p ^ r * i ≡ i [MOD n] := by
    have hq_mod : p ^ (l * q) * i ≡ i [MOD n] := mod_pow_mul_step hl_mod q
    have hcomb : p ^ (l * q) * (p ^ r * i) ≡ i [MOD n] := by
      rw [← mul_assoc, ← pow_add, hdiv]
      exact hpm_mod
    have hinv : p ^ r * (p ^ (l * q) * i) ≡ p ^ r * i [MOD n] := hq_mod.mul_left _
    have hswap : p ^ r * (p ^ (l * q) * i) = p ^ (l * q) * (p ^ r * i) := by ring
    rw [hswap] at hinv
    exact hinv.symm.trans hcomb
  by_cases hr0 : r = 0
  · exact Nat.dvd_of_mod_eq_zero hr0
  · exact absurd hr_mod (hl_min r (Nat.pos_of_ne_zero hr0) hr_lt)

theorem prove_claim_3 : claim_3 := by
  intro m e l hm he hgcd hl
  have hdvd_m : l ∣ m := prove_claim_2 3 m e l Nat.prime_three hm he hl
  rcases hl with ⟨hl_pos, hl_mod, _⟩
  have hl_le : l ≤ m := Nat.le_of_dvd hm hdvd_m
  by_contra hne
  have hl_lt : l < m := Nat.lt_of_le_of_ne hl_le hne
  have h3m_ge : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
  have h3l_ge : 1 ≤ 3 ^ l := Nat.one_le_pow l 3 (by omega)
  have hdvd_diff : (3 ^ m - 1) ∣ (3 ^ l - 1) * e := by
    have hle : e ≤ 3 ^ l * e := Nat.le_mul_of_pos_left e (by omega)
    have hsub : 3 ^ l * e - e = (3 ^ l - 1) * e := by
      rw [Nat.sub_mul, one_mul]
    rw [← hsub]
    exact (Nat.modEq_iff_dvd' hle).mp hl_mod.symm
  have h2_dvd : 2 ∣ 3 ^ m - 1 := by
    have hodd : Odd (3 ^ m) := Odd.pow ⟨1, rfl⟩
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  obtain ⟨h, hh⟩ := h2_dvd
  have h2_dvd_e : 2 ∣ e := by rw [← hgcd]; exact Nat.gcd_dvd_left _ _
  obtain ⟨e', he'⟩ := h2_dvd_e
  have hcop : Nat.Coprime h e' := by
    have : Nat.gcd (2 * e') (2 * h) = 2 := by rw [← he', ← hh]; exact hgcd
    rw [Nat.gcd_mul_left] at this
    have : Nat.gcd e' h = 1 := by omega
    rw [Nat.Coprime, Nat.gcd_comm]
    exact this
  have hh_dvd : h ∣ (3 ^ l - 1) * e' := by
    rw [hh, he'] at hdvd_diff
    obtain ⟨c, hc⟩ := hdvd_diff
    refine ⟨c, ?_⟩
    have : 2 * ((3 ^ l - 1) * e') = 2 * (h * c) := by linarith
    omega
  have hh_dvd_3l : h ∣ 3 ^ l - 1 := hcop.dvd_of_dvd_mul_right hh_dvd
  have h3l_pos : 0 < 3 ^ l - 1 := by
    have : 3 ^ 1 ≤ 3 ^ l := Nat.pow_le_pow_right (by omega) hl_pos
    omega
  have hh_le : h ≤ 3 ^ l - 1 := Nat.le_of_dvd h3l_pos hh_dvd_3l
  have h3m_ge3 : 3 ^ (l + 1) ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hl_lt
  rw [pow_succ] at h3m_ge3
  omega

theorem prove_claim_4 : claim_4 := by
  intro p s n hp hs hn hgcd F _ _ hcard t ht
  classical
  let u : Fˣ := Units.mk0 t ht
  have hcard_u : Fintype.card Fˣ = p ^ s - 1 := by rw [Fintype.card_units, hcard]
  have hbij : Function.Bijective (fun x : Fˣ => x ^ n) := by
    apply Finite.injective_iff_bijective.mp
    intro x y hxy
    dsimp only at hxy
    have hpow : (x * y⁻¹) ^ n = 1 := by
      rw [mul_pow, inv_pow, hxy, mul_inv_cancel]
    have hord1 : orderOf (x * y⁻¹) ∣ n := orderOf_dvd_of_pow_eq_one hpow
    have hord2 : orderOf (x * y⁻¹) ∣ p ^ s - 1 := by
      rw [← hcard_u]; exact orderOf_dvd_card
    have hord_dvd1 : orderOf (x * y⁻¹) ∣ 1 := by
      rw [← hgcd]; exact Nat.dvd_gcd hord2 hord1
    have h1 : x * y⁻¹ = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord_dvd1)
    exact eq_of_mul_inv_eq_one h1
  obtain ⟨v, hv⟩ := hbij.2 u
  refine ⟨(v : F), v.ne_zero, ?_⟩
  have := congrArg Units.val hv
  simpa [u] using this.symm

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  have hnotC1 : ¬ inCycCoset 3 1 1 2 := by
    rintro ⟨s, hs⟩
    have h3s : 3 ^ s % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    rw [Nat.ModEq, mul_one] at hs
    have h2 : 3 ^ 1 - 1 = 2 := by norm_num
    rw [h2, h3s] at hs
    norm_num at hs
  have hCe : isCycCosetSize 3 1 2 1 := by
    refine ⟨Nat.one_pos, ?_, ?_⟩
    · decide
    · intro k hk1 hk2; omega
  have hiff := h 1 2 Nat.one_pos (by omega) (by norm_num) hnotC1 hCe (ZMod 3) (by decide)
    (Units.mk0 (2 : ZMod 3) (by decide)) (by
      intro u
      have hu : (u : ZMod 3) = 1 ∨ (u : ZMod 3) = 2 := by
        have hne := u.ne_zero
        generalize (u : ZMod 3) = x at hne ⊢
        fin_cases x
        · exact absurd rfl hne
        · left; rfl
        · right; rfl
      rcases hu with h1 | h2
      · refine ⟨0, ?_⟩; ext; simpa using h1.symm
      · refine ⟨1, ?_⟩; ext; simpa using h2.symm)
  have hrhs : Even 2 ∧
      (∀ x : ZMod 3, (x + 1) ^ 2 + x ^ 2 + 1 = 0 ↔ x = 1) ∧
      (∀ x : ZMod 3, (x + 1) ^ 2 - x ^ 2 - 1 = 0 ↔ x = 0) := by
    refine ⟨⟨1, rfl⟩, ?_, ?_⟩
    · decide
    · decide
  have hlhs := hiff.mpr hrhs
  rcases hlhs with ⟨_, c, _, _, hwt⟩
  have hle : hammingWeight c ≤ 2 := by
    unfold hammingWeight
    calc (Finset.univ.filter (fun j : Fin (3 ^ 1 - 1) => c j ≠ 0)).card
        ≤ (Finset.univ : Finset (Fin (3 ^ 1 - 1))).card := Finset.card_filter_le _ _
      _ = 2 := by decide
  omega

private theorem refute_example_general {m : ℕ} (hm : 0 < m)
    {F : Type} [Field F] [Fintype F] (hcard : Fintype.card F = 3 ^ m)
    (he_even : Even ((3 ^ m - 1) / 2 + 1)) :
    letI : DecidableEq F := Classical.decEq F
    (Finset.univ.filter (fun x : F =>
      (x + 1) ^ ((3 ^ m - 1) / 2 + 1) + x ^ ((3 ^ m - 1) / 2 + 1) + 1 = 0)).card ≤
      (3 ^ m - 1) / 2 := by
  classical
  have : CharP F 3 := charP_three_of_card_three_pow hm hcard
  have h3_zero : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h2_ne_zero : (2 : F) ≠ 0 := by
    intro h2
    have : (1 : F) = 0 := by linear_combination h3_zero - h2
    exact one_ne_zero this
  set h := (3 ^ m - 1) / 2 with hh_def
  have h2h : 2 * h = 3 ^ m - 1 := by
    have hodd : Odd (3 ^ m) := Odd.pow ⟨1, rfl⟩
    obtain ⟨k, hk⟩ := hodd
    omega
  have hpow_sq : ∀ u : F, u ≠ 0 → u ^ h = 1 ∨ u ^ h = -1 := by
    intro u hu
    have h1 : (u ^ h) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, h2h, ← hcard]
      exact FiniteField.pow_card_sub_one_eq_one u hu
    have hfac : (u ^ h - 1) * (u ^ h + 1) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp hfac with hA | hB
    · exact Or.inl (sub_eq_zero.mp hA)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hB)
  have hsub_roots : ∀ x : F, (x + 1) ^ (h + 1) + x ^ (h + 1) + 1 = 0 → x ^ h = 1 := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_add, one_pow, zero_pow (by omega), add_zero] at hx
      exact h2_ne_zero (by linear_combination hx)
    have hx1 : x + 1 ≠ 0 := by
      intro h0
      have hx_neg1 : x = -1 := eq_neg_of_add_eq_zero_left h0
      rw [h0, zero_pow (by omega), zero_add, hx_neg1, he_even.neg_one_pow] at hx
      exact h2_ne_zero (by linear_combination hx)
    rw [pow_succ, pow_succ] at hx
    rcases hpow_sq (x + 1) hx1 with hA | hA <;> rcases hpow_sq x hx0 with hB | hB
    · rw [hA, hB] at hx
      have : (2 : F) * (x + 1) = 0 := by linear_combination hx
      exact absurd ((mul_eq_zero.mp this).resolve_left h2_ne_zero) hx1
    · rw [hA, hB] at hx
      exact absurd (by linear_combination hx : (2 : F) = 0) h2_ne_zero
    · exact hB
    · rw [hA, hB] at hx
      have : (2 : F) * x = 0 := by linear_combination -hx
      exact absurd ((mul_eq_zero.mp this).resolve_left h2_ne_zero) hx0
  let P : Polynomial F := Polynomial.X ^ h - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    have hpos : 0 < h := by
      have : 3 ^ 1 ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hm
      omega
    have hP_deg : P.natDegree = h := by
      dsimp [P]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow h
      · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact hpos
    rw [hP_deg, Polynomial.natDegree_zero] at hdeg
    omega
  have hP_deg : P.natDegree = h := by
    dsimp [P]
    have hpos : 0 < h := by
      have : 3 ^ 1 ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hm
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow h
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact hpos
  have hsub : Finset.univ.filter (fun x : F => (x + 1) ^ (h + 1) + x ^ (h + 1) + 1 = 0) ⊆
      P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    have hxh : x ^ h = 1 := hsub_roots x (Finset.mem_filter.mp hx).2
    simp [P, hxh]
  calc (Finset.univ.filter (fun x : F => (x + 1) ^ (h + 1) + x ^ (h + 1) + 1 = 0)).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = h := hP_deg

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : Fintype (GaloisField 3 5) := Fintype.ofFinite (GaloisField 3 5)
  have hcard5 : Fintype.card (GaloisField 3 5) = 3 ^ 5 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 5 (by decide)
  have h5 := h (GaloisField 3 5) hcard5
  have hle := refute_example_general (m := 5) (by omega)
    (F := GaloisField 3 5) hcard5 ⟨61, rfl⟩
  dsimp at h5 hle
  omega

theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : Fintype (GaloisField 3 7) := Fintype.ofFinite (GaloisField 3 7)
  have hcard7 : Fintype.card (GaloisField 3 7) = 3 ^ 7 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 7 (by decide)
  have h7 := h (GaloisField 3 7) hcard7
  have hle := refute_example_general (m := 7) (by omega)
    (F := GaloisField 3 7) hcard7 ⟨547, rfl⟩
  dsimp at h7 hle
  omega

theorem prove_claim_8 : claim_8 := by
  intro m h hm_prime hm5 hh_pos hh_le
  set e := (3 ^ (m - 1) - 1) / 2 + 3 ^ h + 1 with he_def
  have hodd_3m1 : Odd (3 ^ (m - 1)) := Odd.pow ⟨1, rfl⟩
  have hodd_3h : Odd (3 ^ h) := Odd.pow ⟨1, rfl⟩
  have h3m1_sub : 2 * ((3 ^ (m - 1) - 1) / 2) = 3 ^ (m - 1) - 1 := by
    obtain ⟨k, hk⟩ := hodd_3m1; omega
  have h2e : 2 * e = 3 ^ (m - 1) + 2 * 3 ^ h + 1 := by
    have : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow (m - 1) 3 (by omega)
    omega
  have he_even : Even e := by
    have hm_odd : Odd m := hm_prime.odd_of_ne_two (by omega)
    obtain ⟨t, ht⟩ := hm_odd
    have h4_dvd : 4 ∣ 3 ^ (m - 1) - 1 := by
      have hm1 : m - 1 = 2 * t := by omega
      rw [hm1, pow_mul]
      have : 3 ^ 2 = 9 := by norm_num
      rw [this]
      have h9 : 9 ^ t % 4 = 1 := by
        rw [Nat.pow_mod]; norm_num
      omega
    obtain ⟨a, ha⟩ := h4_dvd
    obtain ⟨b, hb⟩ := hodd_3h
    have : (3 ^ (m - 1) - 1) / 2 = 2 * a := by omega
    exact ⟨a + b + 1, by omega⟩
  constructor
  · rintro ⟨s, hs⟩
    have h2_dvd : 2 ∣ 3 ^ m - 1 := by
      obtain ⟨k, hk⟩ := Odd.pow (a := 3) (n := m) ⟨1, rfl⟩
      exact ⟨k, by omega⟩
    have hmod2 : 3 ^ s * 1 ≡ e [MOD 2] := hs.of_dvd h2_dvd
    have h3s_odd : 3 ^ s % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    obtain ⟨k, hk⟩ := he_even
    rw [Nat.ModEq, mul_one, h3s_odd] at hmod2
    omega
  · have h3m_eq : 3 ^ m = 3 * 3 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
    have h3h_le : 3 ^ h ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by omega) hh_le
    have h3m1_ge : 81 ≤ 3 ^ (m - 1) := by
      have : 3 ^ 4 ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact this
    have he_lt : e ≤ 3 ^ m - 2 := by omega
    have hm_pos : 0 < m := by omega
    have h1_mod : 3 ^ m * e ≡ e [MOD (3 ^ m - 1)] := by
      have h1 : 3 ^ m ≡ 1 [MOD (3 ^ m - 1)] := by
        set N := 3 ^ m - 1
        have hN : 3 ^ m = N + 1 := by omega
        rw [hN, Nat.ModEq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
      simpa using h1.mul_right e
    refine ⟨hm_pos, h1_mod, ?_⟩
    intro k hk_pos hk_lt hk_mod
    have hex_min : ∃ l, isCycCosetSize 3 m e l := by
      have hex : ∃ l, 0 < l ∧ 3 ^ l * e ≡ e [MOD (3 ^ m - 1)] := ⟨m, hm_pos, h1_mod⟩
      classical
      refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
      intro j hj1 hj2 hj3
      exact Nat.find_min hex hj2 ⟨hj1, hj3⟩
    obtain ⟨l, hl⟩ := hex_min
    have hl_dvd : l ∣ m := prove_claim_2 3 m e l Nat.prime_three hm_pos he_lt hl
    rcases hm_prime.eq_one_or_self_of_dvd l hl_dvd with rfl | rfl
    · rcases hl with ⟨_, h1m, _⟩
      have hdvd : (3 ^ m - 1) ∣ 2 * e := by
        have hle : e ≤ 3 ^ 1 * e := by omega
        have hsub : 3 ^ 1 * e - e = 2 * e := by omega
        rw [← hsub]
        exact (Nat.modEq_iff_dvd' hle).mp h1m.symm
      have h2e_pos : 0 < 2 * e := by omega
      have hle_2e : 3 ^ m - 1 ≤ 2 * e := Nat.le_of_dvd h2e_pos hdvd
      have h2e_le : 2 * e ≤ 3 ^ m - 1 := by
        by_cases hheq : h = m - 1
        · rw [hheq] at h2e
          have hcontra : 2 * e = 3 ^ m + 1 := by omega
          rw [hcontra] at hdvd
          have hdvd2 : (3 ^ m - 1) ∣ 2 := by
            have : 3 ^ m + 1 = (3 ^ m - 1) + 2 := by omega
            rw [this] at hdvd
            exact (Nat.dvd_add_right (dvd_refl _)).mp hdvd
          have : 3 ^ m - 1 ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
          omega
        · have hh_lt : h + 1 ≤ m - 1 := by omega
          have h3h_lt : 3 * 3 ^ h ≤ 3 ^ (m - 1) := by
            rw [mul_comm, ← pow_succ]
            exact Nat.pow_le_pow_right (by omega) hh_lt
          omega
      have heq_2e : 2 * e = 3 ^ m - 1 := by omega
      have hdiff_eq : 3 ^ (m - 1) - 3 ^ h = 1 := by omega
      have h2_dvd_diff : 2 ∣ 3 ^ (m - 1) - 3 ^ h := by
        obtain ⟨a, ha⟩ := hodd_3m1
        obtain ⟨b, hb⟩ := hodd_3h
        exact ⟨a - b, by omega⟩
      rw [hdiff_eq] at h2_dvd_diff
      omega
    · exact hl.2.2 k hk_pos hk_lt hk_mod

theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  have h1 := h 1 ⟨0, rfl⟩ Nat.one_pos (ZMod 3) (by decide) (Units.mk0 (2 : ZMod 3) (by decide)) (by
    intro u
    have hu : (u : ZMod 3) = 1 ∨ (u : ZMod 3) = 2 := by
      have hne := u.ne_zero
      generalize (u : ZMod 3) = x at hne ⊢
      fin_cases x
      · exact absurd rfl hne
      · left; rfl
      · right; rfl
    rcases hu with h1 | h2
    · refine ⟨0, ?_⟩; ext; simpa using h1.symm
    · refine ⟨1, ?_⟩; ext; simpa using h2.symm)
  rcases h1 with ⟨_, c, _, _, hwt⟩
  have hle : hammingWeight c ≤ 2 := by
    unfold hammingWeight
    calc (Finset.univ.filter (fun j : Fin (3 ^ 1 - 1) => c j ≠ 0)).card
        ≤ (Finset.univ : Finset (Fin (3 ^ 1 - 1))).card := Finset.card_filter_le _ _
      _ = 2 := by decide
  omega

theorem prove_claim_12 : claim_12 := by
  intro m hm
  have hmod : 3 ^ m % 11 = 3 ^ (m % 5) % 11 := by
    have hdiv : m = 5 * (m / 5) + m % 5 := (Nat.div_add_mod m 5).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    have h35 : 3 ^ 5 % 11 = 1 := by decide
    rw [h35, one_pow]
    simp
  have hrem : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by
    have hne : m % 5 ≠ 0 := fun h0 => hm (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3m_ge : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
  have hndvd : ¬ (11 ∣ 3 ^ m - 1) := by
    intro hdvd
    have h1 : 3 ^ m % 11 = 1 := by
      obtain ⟨k, hk⟩ := hdvd
      have : 3 ^ m = 11 * k + 1 := by omega
      omega
    rw [hmod] at h1
    rcases hrem with hr | hr | hr | hr <;> rw [hr] at h1 <;> norm_num at h1
  exact Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11) |>.mpr hndvd

theorem prove_claim_13 : claim_13 := by
  intro m hm hm5 F _ _ hcard
  have hgcd : Nat.gcd (3 ^ m - 1) 11 = 1 := by
    rw [Nat.gcd_comm]
    exact prove_claim_12 m hm5
  have hpart1 : ∀ t : F, t ≠ 0 → ∃ β : F, β ≠ 0 ∧ t = β ^ 11 :=
    prove_claim_4 3 m 11 Nat.prime_three hm (by omega) hgcd F hcard
  refine ⟨hpart1, ?_⟩
  intro t ht0 ht1
  have ht1_ne : t + 1 ≠ 0 := fun h0 => ht1 (eq_neg_of_add_eq_zero_left h0)
  obtain ⟨θ, _, hθ⟩ := hpart1 (t + 1) ht1_ne
  obtain ⟨β, _, hβ⟩ := hpart1 t ht0
  refine ⟨θ, β, hθ, hβ, ?_⟩
  rw [← hθ, ← hβ]

end Audit.A2495
