import Mathlib
import Audit.A3787
import Audit.A3787s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3787s7

open scoped BigOperators

private lemma bit_eq_bitAt (m i l : ℕ) :
    Audit.A3787.bit m i l = Audit.A3787s7.bitAt i (m - l) := by
  unfold Audit.A3787.bit Audit.A3787s7.bitAt
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ (m - l)) with h | h <;> simp [h]

private lemma ivar_eq_bit (m i l : ℕ) :
    Audit.A3787s7.ivar m i l = (Audit.A3787.bit m i l : ZMod 2) := by
  unfold Audit.A3787s7.ivar
  rw [bit_eq_bitAt]

private lemma gvar_eq_bit (n g l : ℕ) :
    Audit.A3787s7.gvar n g l = (Audit.A3787.bit n g l : ZMod 2) := by
  unfold Audit.A3787s7.gvar
  rw [bit_eq_bitAt]

private lemma bit_lt_two (m i l : ℕ) : Audit.A3787.bit m i l < 2 :=
  Nat.mod_lt _ (by norm_num)

private lemma bit_mod_two (m i l : ℕ) : Audit.A3787.bit m i l % 2 = Audit.A3787.bit m i l :=
  Nat.mod_eq_of_lt (bit_lt_two m i l)

private lemma zmod2_mul_val (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    (((a : ZMod 2) * (b : ZMod 2)).val : ℕ) = a * b := by
  have hab : a * b < 2 := by nlinarith
  rw [← Nat.cast_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hab]

private lemma xi_eq_xiq_pow (q : ℕ) (a : ZMod q) :
    Audit.A3787.xi q a = Audit.A3787s7.ξq q ^ a.val := by
  unfold Audit.A3787.xi Audit.A3787s7.ξq
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma two_mul_half_eq_zero {q : ℕ} (hq2 : Even q) :
    (2 : ZMod q) * ((q / 2 : ℕ) : ZMod q) = 0 := by
  rcases hq2 with ⟨k, rfl⟩
  have hk : (k + k) / 2 = k := by omega
  rw [hk, show (2 : ZMod (k + k)) * (k : ZMod (k + k)) = ((2 * k : ℕ) : ZMod (k + k)) by push_cast; ring,
    show 2 * k = k + k by ring, ZMod.natCast_self]

private lemma half_neg_eq_half {q : ℕ} (hq2 : Even q) :
    -((q / 2 : ℕ) : ZMod q) = ((q / 2 : ℕ) : ZMod q) := by
  have h2 := two_mul_half_eq_zero hq2
  rw [two_mul] at h2
  exact (eq_neg_of_add_eq_zero_left h2).symm

private lemma half_mul_natCast_mod_two {q : ℕ} (hq2 : Even q) (x : ℕ) :
    ((q / 2 : ℕ) : ZMod q) * ((x % 2 : ℕ) : ZMod q) = ((q / 2 : ℕ) : ZMod q) * (x : ZMod q) := by
  have hx : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
  conv_rhs => rw [hx]
  push_cast
  have h0 : ((q / 2 : ℕ) : ZMod q) * 2 = 0 := by
    rw [mul_comm]
    exact two_mul_half_eq_zero hq2
  calc
    ((q / 2 : ℕ) : ZMod q) * ↑(x % 2)
      = 0 * ↑(x / 2) + ((q / 2 : ℕ) : ZMod q) * ↑(x % 2) := by simp
    _ = ((q / 2 : ℕ) : ZMod q) * 2 * ↑(x / 2) + ((q / 2 : ℕ) : ZMod q) * ↑(x % 2) := by rw [h0]
    _ = ((q / 2 : ℕ) : ZMod q) * (2 * ↑(x / 2) + ↑(x % 2)) := by ring

private lemma accf_eq_ACCF1 {L : ℕ} {A B : Fin L → ℂ} {A' B' : ℕ → ℂ}
    (hA : ∀ i : Fin L, A i = A' i.val) (hB : ∀ i : Fin L, B i = B' i.val) (u : ℤ) :
    Audit.A3787.accf L A B u = Audit.A3787s7.ACCF1 L A' B' u := by
  unfold Audit.A3787.accf Audit.A3787s7.ACCF1
  split_ifs with h1 h2
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hiL : i < L := by omega
    have hiuL : i + u.toNat < L := by omega
    simp [Audit.A3787.seqAt, hiL, hiuL, hA, hB]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hiL : i < L := by omega
    have hiuL : i + (-u).toNat < L := by omega
    simp [Audit.A3787.seqAt, hiL, hiuL, hA, hB]
  · rfl

private lemma isZCP_iff_isZCP1 {L Z : ℕ} {A B : Fin L → ℂ} {A' B' : ℕ → ℂ}
    (hA : ∀ i : Fin L, A i = A' i.val) (hB : ∀ i : Fin L, B i = B' i.val) :
    Audit.A3787.IsZCP L Z A B ↔ Audit.A3787s7.IsZCP1 L Z A' B' := by
  unfold Audit.A3787.IsZCP Audit.A3787s7.IsZCP1 Audit.A3787s7.AACF1
  simp only [accf_eq_ACCF1 hA hA, accf_eq_ACCF1 hB hB]

private lemma aacf2_eq_AACF2 {L1 L2 : ℕ} {C : Fin L1 → Fin L2 → ℂ} {C' : ℕ → ℕ → ℂ}
    (hC : ∀ i : Fin L1, ∀ g : Fin L2, C i g = C' i.val g.val) (u1 u2 : ℤ) :
    Audit.A3787.aacf2 L1 L2 C u1 u2 = Audit.A3787s7.AACF2 L1 L2 C' u1 u2 := by
  unfold Audit.A3787.aacf2 Audit.A3787s7.AACF2
  split_ifs with h1 h2 h3 h4
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    apply Finset.sum_congr rfl
    intro g hg
    rw [Finset.mem_range] at hg
    have hi1 : i < L1 := by omega
    have hi2 : i + u1.toNat < L1 := by omega
    have hg1 : g < L2 := by omega
    have hg2 : g + u2.toNat < L2 := by omega
    simp [Audit.A3787.arrAt, hi1, hi2, hg1, hg2, hC]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    apply Finset.sum_congr rfl
    intro g hg
    rw [Finset.mem_range] at hg
    have hi1 : i < L1 := by omega
    have hi2 : i + u1.toNat < L1 := by omega
    have hg1 : g < L2 := by omega
    have hg2 : g + (-u2).toNat < L2 := by omega
    simp [Audit.A3787.arrAt, hi1, hi2, hg1, hg2, hC]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    apply Finset.sum_congr rfl
    intro g hg
    rw [Finset.mem_range] at hg
    have hi1 : i < L1 := by omega
    have hi2 : i + (-u1).toNat < L1 := by omega
    have hg1 : g < L2 := by omega
    have hg2 : g + u2.toNat < L2 := by omega
    simp [Audit.A3787.arrAt, hi1, hi2, hg1, hg2, hC]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    apply Finset.sum_congr rfl
    intro g hg
    rw [Finset.mem_range] at hg
    have hi1 : i < L1 := by omega
    have hi2 : i + (-u1).toNat < L1 := by omega
    have hg1 : g < L2 := by omega
    have hg2 : g + (-u2).toNat < L2 := by omega
    simp [Audit.A3787.arrAt, hi1, hi2, hg1, hg2, hC]
  · rfl

private lemma isZCAP_iff_isZCAP2 {L1 L2 Z1 Z2 : ℕ} {C D : Fin L1 → Fin L2 → ℂ} {C' D' : ℕ → ℕ → ℂ}
    (hC : ∀ i : Fin L1, ∀ g : Fin L2, C i g = C' i.val g.val)
    (hD : ∀ i : Fin L1, ∀ g : Fin L2, D i g = D' i.val g.val) :
    Audit.A3787.IsZCAP L1 L2 Z1 Z2 C D ↔ Audit.A3787s7.IsZCAP2 L1 L2 Z1 Z2 C' D' := by
  unfold Audit.A3787.IsZCAP Audit.A3787s7.IsZCAP2
  simp only [aacf2_eq_AACF2 hC, aacf2_eq_AACF2 hD]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun u1 u2 _ hu1 _ hu2 hne => h u1 u2 hu1 hu2 hne⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun u1 u2 hu1 hu2 hne => h u1 u2 (abs_nonneg _) hu1 (abs_nonneg _) hu2 hne⟩

private lemma permAt_bijOn {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Set.BijOn (Audit.A3787.permAt π) (Set.Icc 1 m) (Set.Icc 1 m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    rcases hl with ⟨hl1, hlm⟩
    have h : l - 1 < m := by omega
    simp only [Audit.A3787.permAt, h, ↓reduceDIte]
    have hlt := (π ⟨l - 1, h⟩).isLt
    exact ⟨Nat.succ_pos _, hlt⟩
  · intro l₁ hl₁ l₂ hl₂ heq
    rcases hl₁ with ⟨hl₁1, hl₁m⟩
    rcases hl₂ with ⟨hl₂1, hl₂m⟩
    have h₁ : l₁ - 1 < m := by omega
    have h₂ : l₂ - 1 < m := by omega
    simp only [Audit.A3787.permAt, h₁, h₂, ↓reduceDIte] at heq
    have hval : (π ⟨l₁ - 1, h₁⟩).val = (π ⟨l₂ - 1, h₂⟩).val := by omega
    have hfin : (⟨l₁ - 1, h₁⟩ : Fin m) = ⟨l₂ - 1, h₂⟩ := π.injective (Fin.ext hval)
    have hsub : l₁ - 1 = l₂ - 1 := congrArg Fin.val hfin
    omega
  · intro y hy
    rcases hy with ⟨hy1, hym⟩
    have hy' : y - 1 < m := by omega
    let x := (π.symm ⟨y - 1, hy'⟩).val + 1
    refine ⟨x, ⟨Nat.succ_pos _, Nat.succ_le_of_lt (π.symm ⟨y - 1, hy'⟩).isLt⟩, ?_⟩
    have hx' : x - 1 < m := by simp [x]
    dsimp [Audit.A3787.permAt]
    rw [dif_pos hx']
    have hfin : (⟨x - 1, hx'⟩ : Fin m) = π.symm ⟨y - 1, hy'⟩ := by
      ext; simp [x]
    rw [hfin, π.apply_symm_apply]
    simp; omega

private noncomputable def permOfBijOn {m : ℕ} {π : ℕ → ℕ}
    (hπ : Set.BijOn π (Set.Icc 1 m) (Set.Icc 1 m)) : Equiv.Perm (Fin m) :=
  let e1 : Fin m ≃ Set.Icc 1 m :=
    { toFun := fun i => ⟨i.val + 1, Nat.succ_pos _, i.isLt⟩
      invFun := fun x => ⟨x.val - 1, by rcases x.property with ⟨h1, hm⟩; omega⟩
      left_inv := fun i => by ext; simp
      right_inv := fun x => by ext; rcases x.property with ⟨h1, hm⟩; simp; omega }
  e1.trans ((hπ.equiv π).trans e1.symm)

private lemma permAt_permOfBijOn {m : ℕ} {π : ℕ → ℕ}
    (hπ : Set.BijOn π (Set.Icc 1 m) (Set.Icc 1 m)) {l : ℕ} (hl : l ∈ Set.Icc 1 m) :
    Audit.A3787.permAt (permOfBijOn hπ) l = π l := by
  rcases hl with ⟨hl1, hlm⟩
  have h : l - 1 < m := by omega
  simp only [Audit.A3787.permAt, h, ↓reduceDIte]
  simp only [permOfBijOn, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  have hsub : (l - 1) + 1 = l := by omega
  have heq : (hπ.equiv π ⟨l, ⟨hl1, hlm⟩⟩).val = π l := rfl
  simp only [hsub]
  rw [heq]
  have hmem : π l ∈ Set.Icc 1 m := hπ.mapsTo ⟨hl1, hlm⟩
  rcases hmem with ⟨h1, _⟩
  omega

/-! Davis-Jedwab lemma for IsGDJ1 -/

private lemma ξq_pow_q {q : ℕ} (hq : 0 < q) : Audit.A3787s7.ξq q ^ q = 1 := by
  unfold Audit.A3787s7.ξq
  rw [← Complex.exp_nat_mul]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have harg : (q : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma ξq_pow_zmod_add {q : ℕ} (hq : 0 < q) (a b : ZMod q) :
    Audit.A3787s7.ξq q ^ (a + b).val = Audit.A3787s7.ξq q ^ a.val * Audit.A3787s7.ξq q ^ b.val := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [ZMod.val_add]
  have hdiv : a.val + b.val = q * ((a.val + b.val) / q) + (a.val + b.val) % q :=
    (Nat.div_add_mod (a.val + b.val) q).symm
  calc
    Audit.A3787s7.ξq q ^ ((a.val + b.val) % q)
      = 1 * Audit.A3787s7.ξq q ^ ((a.val + b.val) % q) := by simp
    _ = (Audit.A3787s7.ξq q ^ q) ^ ((a.val + b.val) / q) * Audit.A3787s7.ξq q ^ ((a.val + b.val) % q) := by
      rw [ξq_pow_q hq, one_pow]
    _ = Audit.A3787s7.ξq q ^ (q * ((a.val + b.val) / q)) * Audit.A3787s7.ξq q ^ ((a.val + b.val) % q) := by
      rw [← pow_mul]
    _ = Audit.A3787s7.ξq q ^ (q * ((a.val + b.val) / q) + (a.val + b.val) % q) := by
      rw [← pow_add]
    _ = Audit.A3787s7.ξq q ^ (a.val + b.val) := by rw [← hdiv]
    _ = Audit.A3787s7.ξq q ^ a.val * Audit.A3787s7.ξq q ^ b.val := pow_add _ _ _

private lemma ξq_pow_mul_star {q : ℕ} (a : ZMod q) :
    Audit.A3787s7.ξq q ^ a.val * starRingEnd ℂ (Audit.A3787s7.ξq q ^ a.val) = 1 := by
  unfold Audit.A3787s7.ξq
  rw [← Complex.exp_nat_mul, ← Complex.exp_conj, ← Complex.exp_add]
  have hconj : (starRingEnd ℂ) ((a.val : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ))) =
      -((a.val : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ))) := by
    simp only [map_mul, map_div₀, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj, add_neg_cancel, Complex.exp_zero]

private lemma star_ξq_pow {q : ℕ} (hq : 0 < q) (a : ZMod q) :
    starRingEnd ℂ (Audit.A3787s7.ξq q ^ a.val) = Audit.A3787s7.ξq q ^ (-a).val := by
  have h1 : Audit.A3787s7.ξq q ^ a.val * starRingEnd ℂ (Audit.A3787s7.ξq q ^ a.val) = 1 :=
    ξq_pow_mul_star a
  have h2 : Audit.A3787s7.ξq q ^ a.val * Audit.A3787s7.ξq q ^ (-a).val = 1 := by
    rw [← ξq_pow_zmod_add hq, add_neg_cancel, ZMod.val_zero, pow_zero]
  have hne : Audit.A3787s7.ξq q ^ a.val ≠ 0 := by
    unfold Audit.A3787s7.ξq
    exact pow_ne_zero _ (Complex.exp_ne_zero _)
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma ξq_pow_half {q : ℕ} (hq : 0 < q) (hq2 : Even q) :
    Audit.A3787s7.ξq q ^ ((q / 2 : ℕ) : ZMod q).val = -1 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hlt : q / 2 < q := Nat.div_lt_self hq (by norm_num)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  unfold Audit.A3787s7.ξq
  rw [← Complex.exp_nat_mul]
  rcases hq2 with ⟨k, rfl⟩
  have hk0 : (k : ℂ) ≠ 0 := by
    have : 0 < k := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hkdiv : (k + k) / 2 = k := by omega
  rw [hkdiv]
  have harg : (k : ℂ) * (2 * Real.pi * Complex.I / ((k + k : ℕ) : ℂ)) = Real.pi * Complex.I := by
    push_cast
    field_simp
    ring
  rw [harg, Complex.exp_pi_mul_I]

private lemma aacf1_neg_eq_star (L : ℕ) (A : ℕ → ℂ) (u : ℤ) (hu : u < 0) :
    Audit.A3787s7.AACF1 L A u = starRingEnd ℂ (Audit.A3787s7.AACF1 L A (-u)) := by
  unfold Audit.A3787s7.AACF1 Audit.A3787s7.ACCF1
  split_ifs with h1 h2 h3 h4
  · omega
  · omega
  · omega
  · simp only [map_sum, map_mul, starRingEnd_self_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
  · omega
  · omega
  · omega
  · omega
  · rfl

private def flipBit (x b : ℕ) : ℕ :=
  if x.testBit b then x - 2 ^ b else x + 2 ^ b

private lemma flipBit_lt_two_pow {x b n : ℕ} (hx : x < 2 ^ n) (hb : b < n) :
    flipBit x b < 2 ^ n := by
  unfold flipBit
  by_cases h : x.testBit b = true
  · rw [if_pos h]
    have hpos : 0 < 2 ^ b := Nat.pow_pos (by norm_num)
    omega
  · rw [if_neg h]
    have hmod : x / 2 ^ b % 2 = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at h
      simp at h
      exact h
    have hpow : 2 ^ n = 2 ^ b * 2 ^ (n - b) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hb)]
    have hdiv : x / 2 ^ b < 2 ^ (n - b) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by norm_num))]
      linarith [hpow]
    have heven : 2 ∣ 2 ^ (n - b) := by
      have : n - b = (n - b - 1) + 1 := by omega
      rw [this, pow_succ]
      exact dvd_mul_left 2 _
    have hdiv_le : x / 2 ^ b + 2 ≤ 2 ^ (n - b) := by
      rcases heven with ⟨t, ht⟩
      omega
    have hx_eq : x = 2 ^ b * (x / 2 ^ b) + x % 2 ^ b := (Nat.div_add_mod x (2 ^ b)).symm
    have hrem : x % 2 ^ b < 2 ^ b := Nat.mod_lt x (Nat.pow_pos (by norm_num))
    nlinarith [hpow]

private lemma flipBit_add_eq {i u b : ℕ} (h : i.testBit b = (i + u).testBit b) :
    flipBit (i + u) b = flipBit i b + u := by
  unfold flipBit
  rw [← h]
  split_ifs with hb
  · have h1 : i / 2 ^ b % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hb
      simpa using hb
    have h2 : 1 ≤ i / 2 ^ b := by
      by_contra hlt
      have h0 : i / 2 ^ b = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hlt)
      rw [h0] at h1
      norm_num at h1
    have h3 : 2 ^ b ≤ i := by
      calc 2 ^ b = 2 ^ b * 1 := (mul_one _).symm
        _ ≤ 2 ^ b * (i / 2 ^ b) := Nat.mul_le_mul_left _ h2
        _ ≤ 2 ^ b * (i / 2 ^ b) + i % 2 ^ b := Nat.le_add_right _ _
        _ = i := Nat.div_add_mod i (2 ^ b)
    omega
  · omega

private lemma testBit_add_two_pow_of_false {x b l : ℕ} (hx : x.testBit b = false) :
    (x + 2 ^ b).testBit l = if l = b then true else x.testBit l := by
  have hx0 : x / 2 ^ b % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hx
    simpa using hx
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rcases lt_trichotomy l b with hlt | rfl | hgt
  · have hne : l ≠ b := hlt.ne
    simp only [hne, ↓reduceIte]
    have hpow : 2 ^ b = 2 ^ l * 2 ^ (b - l) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num))]
    have heven : 2 ^ (b - l) % 2 = 0 := by
      have : b - l = (b - l - 1) + 1 := by omega
      rw [this, pow_succ]
      omega
    simp [Nat.add_mod, heven]
  · simp only [↓reduceIte]
    rw [Nat.add_div_right _ (Nat.pow_pos (by norm_num))]
    simp [Nat.add_mod, hx0]
  · have hne : l ≠ b := hgt.ne'
    simp only [hne, ↓reduceIte]
    have hpow : 2 ^ l = 2 ^ b * 2 ^ (l - b) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
    have hrem : x % 2 ^ l + 2 ^ b < 2 ^ l := by
      have h1 : x % 2 ^ l = 2 ^ b * ((x % 2 ^ l) / 2 ^ b) + (x % 2 ^ l) % 2 ^ b :=
        (Nat.div_add_mod _ _).symm
      have h2 : (x % 2 ^ l) / 2 ^ b % 2 = 0 := by
        have hdvd : 2 ∣ 2 ^ (l - b) := by
          have : l - b = (l - b - 1) + 1 := by omega
          rw [this, pow_succ]; exact dvd_mul_left 2 _
        rw [hpow, mul_comm (2 ^ b), Nat.mod_mul_left_div_self]
        rcases hdvd with ⟨t, ht⟩
        rw [ht, Nat.mod_mul_right_mod]
        exact hx0
      have h3 : (x % 2 ^ l) / 2 ^ b < 2 ^ (l - b) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by norm_num))]
        calc x % 2 ^ l < 2 ^ l := Nat.mod_lt _ (Nat.pow_pos (by norm_num))
        _ = 2 ^ (l - b) * 2 ^ b := by rw [hpow, mul_comm]
      have heven : 2 ∣ 2 ^ (l - b) := by
        have : l - b = (l - b - 1) + 1 := by omega
        rw [this, pow_succ]; exact dvd_mul_left 2 _
      have h4 : (x % 2 ^ l) / 2 ^ b + 2 ≤ 2 ^ (l - b) := by
        rcases heven with ⟨t, ht⟩; omega
      have h5 : (x % 2 ^ l) % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.pow_pos (by norm_num))
      calc x % 2 ^ l + 2 ^ b = 2 ^ b * (x % 2 ^ l / 2 ^ b) + x % 2 ^ l % 2 ^ b + 2 ^ b := by rw [← h1]
      _ < 2 ^ b * (x % 2 ^ l / 2 ^ b + 2) := by linarith
      _ ≤ 2 ^ b * 2 ^ (l - b) := Nat.mul_le_mul_left _ h4
      _ = 2 ^ l := hpow.symm
    have hx_eq : x + 2 ^ b = 2 ^ l * (x / 2 ^ l) + (x % 2 ^ l + 2 ^ b) := by
      have := (Nat.div_add_mod x (2 ^ l)).symm
      omega
    have hdiv : (x + 2 ^ b) / 2 ^ l = x / 2 ^ l := by
      rw [hx_eq, Nat.mul_add_div (Nat.pow_pos (by norm_num)), Nat.div_eq_of_lt hrem, add_zero]
    rw [hdiv]

private lemma testBit_flipBit (x b l : ℕ) :
    (flipBit x b).testBit l = if l = b then !(x.testBit b) else x.testBit l := by
  unfold flipBit
  by_cases h : x.testBit b = true
  · rw [if_pos h]
    have h1 : x / 2 ^ b % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at h
      simpa using h
    have h2 : 1 ≤ x / 2 ^ b := by
      by_contra hlt
      have h0 : x / 2 ^ b = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hlt)
      rw [h0] at h1
      norm_num at h1
    have h3 : 2 ^ b ≤ x := by
      calc 2 ^ b = 2 ^ b * 1 := (mul_one _).symm
        _ ≤ 2 ^ b * (x / 2 ^ b) := Nat.mul_le_mul_left _ h2
        _ ≤ 2 ^ b * (x / 2 ^ b) + x % 2 ^ b := Nat.le_add_right _ _
        _ = x := Nat.div_add_mod x (2 ^ b)
    have hy : (x - 2 ^ b).testBit b = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hsub : (x - 2 ^ b) / 2 ^ b = x / 2 ^ b - 1 := by
        have hsum : x = (x - 2 ^ b) + 2 ^ b := (Nat.sub_add_cancel h3).symm
        conv_rhs => rw [hsum]
        rw [Nat.add_div_right _ (Nat.pow_pos (by norm_num)), Nat.add_sub_cancel]
      simp [hsub]; omega
    have hsum := testBit_add_two_pow_of_false (x := x - 2 ^ b) (b := b) (l := l) hy
    rw [Nat.sub_add_cancel h3] at hsum
    by_cases hlb : l = b
    · rw [if_pos hlb, hlb, hy, h]; rfl
    · rw [if_neg hlb] at hsum ⊢; exact hsum.symm
  · rw [if_neg h]
    have hf : x.testBit b = false := Bool.eq_false_iff.mpr h
    have hsum := testBit_add_two_pow_of_false (x := x) (b := b) (l := l) hf
    by_cases hlb : l = b
    · rw [if_pos hlb] at hsum ⊢; rw [hf]; exact hsum
    · rw [if_neg hlb] at hsum ⊢; exact hsum

private lemma flipBit_involutive (x b : ℕ) : flipBit (flipBit x b) b = x := by
  apply Nat.eq_of_testBit_eq
  intro l
  simp only [testBit_flipBit]
  by_cases h : l = b <;> simp [h]

private lemma exists_diff_bit {i j n : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) (hne : i ≠ j) :
    ∃ l ∈ Finset.Icc 1 n, Audit.A3787s7.bitAt i (n - l) ≠ Audit.A3787s7.bitAt j (n - l) := by
  by_contra hno
  push Not at hno
  apply hne
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < n
  · have hl : n - b ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hbit := hno (n - b) hl
    have hsub : n - (n - b) = b := by omega
    rw [hsub] at hbit
    unfold Audit.A3787s7.bitAt at hbit
    cases hi_b : i.testBit b <;> cases hj_b : j.testBit b <;> simp_all
  · have hbn : n ≤ b := by omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) hbn)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) hbn))]

private lemma gdj_isZCP1
    (q n : ℕ) (hq : 0 < q) (hq2 : Even q) (_hn : 0 < n)
    (π : ℕ → ℕ) (vv : ℕ → ZMod q)
    (hπ : Set.BijOn π (Set.Icc 1 n) (Set.Icc 1 n)) :
    let c : ℕ → ZMod q := fun g =>
      ((q / 2 : ℕ) : ZMod q) * (∑ l ∈ Finset.Icc 1 (n - 1),
        ((Audit.A3787s7.gvar n g (π l) * Audit.A3787s7.gvar n g (π (l + 1))).val : ZMod q))
        + (∑ l ∈ Finset.Icc 1 n, vv l * (Audit.A3787s7.gvar n g l).val) + vv 0
    let d : ℕ → ZMod q := fun g => c g + ((q / 2 : ℕ) : ZMod q) * (Audit.A3787s7.gvar n g (π 1)).val
    Audit.A3787s7.IsGDJ1 q (2 ^ n) c d := by
  intro c d
  refine ⟨le_rfl, ?_, ?_⟩
  · unfold Audit.A3787s7.AACF1 Audit.A3787s7.ACCF1
    have hpos : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < (2 ^ n : ℕ) := ⟨le_rfl, by positivity⟩
    simp only [hpos, and_self, ↓reduceIte, Int.toNat_zero, Nat.sub_zero]
    have hterm : ∀ f : ℕ → ZMod q, ∀ i ∈ Finset.range (2 ^ n),
        Audit.A3787s7.seqξ q (2 ^ n) f (i + 0) * starRingEnd ℂ (Audit.A3787s7.seqξ q (2 ^ n) f i) = 1 := by
      intro f i hi
      rw [Finset.mem_range] at hi
      simp only [Audit.A3787s7.seqξ, add_zero, hi, ↓reduceIte, ξq_pow_mul_star]
    rw [Finset.sum_congr rfl (hterm c), Finset.sum_congr rfl (hterm d)]
    simp; ring
  · intro u hu1 hu2 hune
    suffices hpos : ∀ (u' : ℕ), 0 < u' → u' < 2 ^ n →
        Audit.A3787s7.AACF1 (2 ^ n) (Audit.A3787s7.seqξ q (2 ^ n) c) (u' : ℤ) +
        Audit.A3787s7.AACF1 (2 ^ n) (Audit.A3787s7.seqξ q (2 ^ n) d) (u' : ℤ) = 0 by
      rcases lt_or_gt_of_ne hune with hu_neg | hu_pos
      · have h_eq := hpos (-u).toNat (by omega) (by omega)
        have hcast : ((-u).toNat : ℤ) = -u := by omega
        rw [hcast] at h_eq
        rw [aacf1_neg_eq_star _ _ _ hu_neg, aacf1_neg_eq_star _ _ _ hu_neg, ← map_add, h_eq, map_zero]
      · have h_eq := hpos u.toNat (by omega) (by omega)
        have hcast : (u.toNat : ℤ) = u := by omega
        rwa [hcast] at h_eq
    intro u' hu'_pos hu'_lt
    unfold Audit.A3787s7.AACF1 Audit.A3787s7.ACCF1
    have hu'_cond : (0 : ℤ) ≤ (u' : ℤ) ∧ (u' : ℤ) < (2 ^ n : ℕ) := ⟨by omega, by omega⟩
    simp only [hu'_cond, and_self, ↓reduceIte, Int.toNat_natCast]
    have hsum_simp : ∀ f : ℕ → ZMod q,
        ∑ i ∈ Finset.range (2 ^ n - u'),
          Audit.A3787s7.seqξ q (2 ^ n) f (i + u') * starRingEnd ℂ (Audit.A3787s7.seqξ q (2 ^ n) f i) =
        ∑ i ∈ Finset.range (2 ^ n - u'),
          Audit.A3787s7.ξq q ^ (f (i + u') - f i).val := by
      intro f
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hi1 : i + u' < 2 ^ n := by omega
      have hi2 : i < 2 ^ n := by omega
      simp only [Audit.A3787s7.seqξ, hi1, hi2, ↓reduceIte, star_ξq_pow hq, ← ξq_pow_zmod_add hq,
        sub_eq_add_neg]
    rw [hsum_simp c, hsum_simp d, ← Finset.sum_add_distrib]
    let S := Finset.range (2 ^ n - u')
    let diffSet : ℕ → Finset ℕ := fun i =>
      (Finset.Icc 1 n).filter (fun k =>
        Audit.A3787s7.bitAt i (n - π k) ≠ Audit.A3787s7.bitAt (i + u') (n - π k))
    have hdiff_ne : ∀ i ∈ S, (diffSet i).Nonempty := by
      intro i hi
      rw [Finset.mem_range] at hi
      obtain ⟨l, hl, hbit⟩ := exists_diff_bit (i := i) (j := i + u') (n := n)
        (by omega) (by omega) (by omega)
      have hl' : l ∈ Set.Icc 1 n := Finset.mem_Icc.mp hl
      obtain ⟨k, hk, hπk⟩ := hπ.surjOn hl'
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk, ?_⟩⟩
      rwa [hπk]
    let kmin : ℕ → ℕ := fun i =>
      if h : (diffSet i).Nonempty then (diffSet i).min' h else 0
    have hkmin_mem : ∀ i ∈ S, kmin i ∈ diffSet i := by
      intro i hi
      rw [show kmin i = (diffSet i).min' (hdiff_ne i hi) from dif_pos (hdiff_ne i hi)]
      exact Finset.min'_mem _ _
    have hkmin_min : ∀ i ∈ S, ∀ r, 1 ≤ r → r < kmin i →
        Audit.A3787s7.bitAt i (n - π r) = Audit.A3787s7.bitAt (i + u') (n - π r) := by
      intro i hi r hr1 hrk
      by_contra hne
      have hk_in : kmin i ∈ diffSet i := hkmin_mem i hi
      have hkn : kmin i ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_in).1).2
      have hr_in : r ∈ diffSet i := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, by omega⟩, hne⟩
      have hle : kmin i ≤ r := by
        rw [show kmin i = (diffSet i).min' (hdiff_ne i hi) from dif_pos (hdiff_ne i hi)]
        exact Finset.min'_le _ _ hr_in
      omega
    let S1 := S.filter (fun i => kmin i = 1)
    let S2 := S.filter (fun i => kmin i ≠ 1)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => kmin i = 1)]
    have hS1_zero : ∑ i ∈ S1, (Audit.A3787s7.ξq q ^ (c (i + u') - c i).val +
        Audit.A3787s7.ξq q ^ (d (i + u') - d i).val) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_filter] at hi
      rcases hi with ⟨hiS, hk1⟩
      have hk_in := hkmin_mem i hiS
      rw [hk1, Finset.mem_filter] at hk_in
      have hdiff1 : Audit.A3787s7.bitAt i (n - π 1) ≠ Audit.A3787s7.bitAt (i + u') (n - π 1) := hk_in.2
      have hdiff_zmod : ((Audit.A3787s7.gvar n (i + u') (π 1)).val : ZMod q) -
          ((Audit.A3787s7.gvar n i (π 1)).val : ZMod q) = 1 ∨
          ((Audit.A3787s7.gvar n (i + u') (π 1)).val : ZMod q) -
          ((Audit.A3787s7.gvar n i (π 1)).val : ZMod q) = -1 := by
        unfold Audit.A3787s7.gvar Audit.A3787s7.bitAt at *
        cases hi_b : i.testBit (n - π 1) <;> cases hj_b : (i + u').testBit (n - π 1) <;>
          simp_all [ZMod.val_one, ZMod.val_zero]
      have hhalf_diff : ((q / 2 : ℕ) : ZMod q) * ((Audit.A3787s7.gvar n (i + u') (π 1)).val : ZMod q) -
          ((q / 2 : ℕ) : ZMod q) * ((Audit.A3787s7.gvar n i (π 1)).val : ZMod q) =
          ((q / 2 : ℕ) : ZMod q) := by
        rcases hdiff_zmod with h | h
        · calc ((q / 2 : ℕ) : ZMod q) * ↑(Audit.A3787s7.gvar n (i + u') (π 1)).val -
              ((q / 2 : ℕ) : ZMod q) * ↑(Audit.A3787s7.gvar n i (π 1)).val
            = ((q / 2 : ℕ) : ZMod q) * (↑(Audit.A3787s7.gvar n (i + u') (π 1)).val -
              ↑(Audit.A3787s7.gvar n i (π 1)).val) := by ring
          _ = ((q / 2 : ℕ) : ZMod q) * 1 := by rw [h]
          _ = ((q / 2 : ℕ) : ZMod q) := mul_one _
        · calc ((q / 2 : ℕ) : ZMod q) * ↑(Audit.A3787s7.gvar n (i + u') (π 1)).val -
              ((q / 2 : ℕ) : ZMod q) * ↑(Audit.A3787s7.gvar n i (π 1)).val
            = ((q / 2 : ℕ) : ZMod q) * (↑(Audit.A3787s7.gvar n (i + u') (π 1)).val -
              ↑(Audit.A3787s7.gvar n i (π 1)).val) := by ring
          _ = ((q / 2 : ℕ) : ZMod q) * (-1) := by rw [h]
          _ = -((q / 2 : ℕ) : ZMod q) := by ring
          _ = ((q / 2 : ℕ) : ZMod q) := half_neg_eq_half hq2
      have hd_eq : d (i + u') - d i = (c (i + u') - c i) + ((q / 2 : ℕ) : ZMod q) := by
        dsimp [d]
        linear_combination hhalf_diff
      rw [hd_eq, ξq_pow_zmod_add hq, ξq_pow_half hq hq2]
      ring
    rw [hS1_zero, zero_add]
    let f : ℕ → ℕ := fun i => flipBit i (n - π (kmin i - 1))
    have hf_props : ∀ i ∈ S2, f i ∈ S2 ∧ kmin (f i) = kmin i ∧
        f i + u' = flipBit (i + u') (n - π (kmin i - 1)) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rcases hi with ⟨hiS, hk_ne1⟩
      have hk_in := hkmin_mem i hiS
      rw [Finset.mem_filter, Finset.mem_Icc] at hk_in
      rcases hk_in with ⟨⟨hk1, hkn⟩, hdiffk⟩
      have hk2 : 2 ≤ kmin i := by omega
      have hkm1_mem : kmin i - 1 ∈ Set.Icc 1 n := ⟨by omega, by omega⟩
      have hπkm1_mem := hπ.mapsTo hkm1_mem
      have hb_lt : n - π (kmin i - 1) < n := by rcases hπkm1_mem with ⟨h1, h2⟩; omega
      have hagree_km1 := hkmin_min i hiS (kmin i - 1) (by omega) (by omega)
      have htb_agree : i.testBit (n - π (kmin i - 1)) = (i + u').testBit (n - π (kmin i - 1)) := by
        unfold Audit.A3787s7.bitAt at hagree_km1
        cases hi_b : i.testBit (n - π (kmin i - 1)) <;>
          cases hj_b : (i + u').testBit (n - π (kmin i - 1)) <;> simp_all
      have hf_add : f i + u' = flipBit (i + u') (n - π (kmin i - 1)) :=
        (flipBit_add_eq htb_agree).symm
      have hiS' : i + u' < 2 ^ n := by rw [Finset.mem_range] at hiS; omega
      have hf_add_lt : f i + u' < 2 ^ n := by
        rw [hf_add]
        exact flipBit_lt_two_pow hiS' hb_lt
      have hfS : f i ∈ S := Finset.mem_range.mpr (by omega)
      have hkmin_f : kmin (f i) = kmin i := by
        have hbit_eq : ∀ r ∈ Set.Icc 1 n, r ≠ kmin i - 1 →
            Audit.A3787s7.bitAt (f i) (n - π r) = Audit.A3787s7.bitAt i (n - π r) ∧
            Audit.A3787s7.bitAt (f i + u') (n - π r) = Audit.A3787s7.bitAt (i + u') (n - π r) := by
          intro r hr hne
          have hπ_ne : π r ≠ π (kmin i - 1) := fun heq => hne (hπ.injOn hr hkm1_mem heq)
          have hπr_mem := hπ.mapsTo hr
          have hpos1 : n - π r ≠ n - π (kmin i - 1) := by
            rcases hπr_mem with ⟨_, _⟩
            rcases hπkm1_mem with ⟨_, _⟩
            omega
          constructor
          · unfold Audit.A3787s7.bitAt
            rw [testBit_flipBit, if_neg hpos1]
          · unfold Audit.A3787s7.bitAt
            rw [hf_add, testBit_flipBit, if_neg hpos1]
        have hkm1_agree : Audit.A3787s7.bitAt (f i) (n - π (kmin i - 1)) =
            Audit.A3787s7.bitAt (f i + u') (n - π (kmin i - 1)) := by
          unfold Audit.A3787s7.bitAt
          rw [testBit_flipBit, if_pos rfl,
              hf_add, testBit_flipBit, if_pos rfl, htb_agree]
        have hk_diff_f : Audit.A3787s7.bitAt (f i) (n - π (kmin i)) ≠
            Audit.A3787s7.bitAt (f i + u') (n - π (kmin i)) := by
          have := hbit_eq (kmin i) ⟨hk1, hkn⟩ (by omega)
          rw [this.1, this.2]
          exact hdiffk
        have hk_mem_f : kmin i ∈ diffSet (f i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, hk_diff_f⟩
        have hle : kmin (f i) ≤ kmin i := by
          rw [show kmin (f i) = (diffSet (f i)).min' (hdiff_ne (f i) hfS) from
            dif_pos (hdiff_ne (f i) hfS)]
          exact Finset.min'_le _ _ hk_mem_f
        have hge : kmin i ≤ kmin (f i) := by
          by_contra hlt
          have hmem := hkmin_mem (f i) hfS
          rw [Finset.mem_filter, Finset.mem_Icc] at hmem
          rcases hmem with ⟨⟨h1, h2⟩, hdiff_r⟩
          by_cases heq : kmin (f i) = kmin i - 1
          · rw [heq] at hdiff_r; exact hdiff_r hkm1_agree
          · have := hbit_eq (kmin (f i)) ⟨h1, h2⟩ heq
            rw [this.1, this.2] at hdiff_r
            exact hdiff_r (hkmin_min i hiS (kmin (f i)) h1 (by omega))
        omega
      exact ⟨Finset.mem_filter.mpr ⟨hfS, by rw [hkmin_f]; exact hk_ne1⟩, hkmin_f, hf_add⟩
    have hf_invol : ∀ i ∈ S2, f (f i) = i := by
      intro i hi
      have hk_eq := (hf_props i hi).2.1
      dsimp [f]
      rw [hk_eq, flipBit_involutive]
    have hf_val : ∀ i ∈ S2,
        c (f i + u') - c (f i) = (c (i + u') - c i) + ((q / 2 : ℕ) : ZMod q) ∧
        d (f i + u') - d (f i) = (d (i + u') - d i) + ((q / 2 : ℕ) : ZMod q) := by
      intro i hi
      obtain ⟨_, _, hf_add⟩ := hf_props i hi
      rw [Finset.mem_filter] at hi
      rcases hi with ⟨hiS, hk_ne1⟩
      have hk_in := hkmin_mem i hiS
      rw [Finset.mem_filter, Finset.mem_Icc] at hk_in
      rcases hk_in with ⟨⟨hk1, hkn⟩, hdiffk⟩
      have hk2 : 2 ≤ kmin i := by omega
      have hkm1_mem : kmin i - 1 ∈ Set.Icc 1 n := ⟨by omega, by omega⟩
      have hπkm1_mem := hπ.mapsTo hkm1_mem
      let b := n - π (kmin i - 1)
      have hagree_km1 := hkmin_min i hiS (kmin i - 1) (by omega) (by omega)
      -- Linear part is invariant
      have hlin : (∑ l ∈ Finset.Icc 1 n, vv l * ((Audit.A3787s7.gvar n (f i + u') l).val : ZMod q)) -
          (∑ l ∈ Finset.Icc 1 n, vv l * ((Audit.A3787s7.gvar n (f i) l).val : ZMod q)) =
          (∑ l ∈ Finset.Icc 1 n, vv l * ((Audit.A3787s7.gvar n (i + u') l).val : ZMod q)) -
          (∑ l ∈ Finset.Icc 1 n, vv l * ((Audit.A3787s7.gvar n i l).val : ZMod q)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro l hl
        rw [Finset.mem_Icc] at hl
        by_cases hlb : l = π (kmin i - 1)
        · subst hlb
          have h1 : Audit.A3787s7.gvar n (i + u') (π (kmin i - 1)) = Audit.A3787s7.gvar n i (π (kmin i - 1)) := by
            unfold Audit.A3787s7.gvar; rw [hagree_km1]
          have h2 : Audit.A3787s7.gvar n (f i + u') (π (kmin i - 1)) = Audit.A3787s7.gvar n (f i) (π (kmin i - 1)) := by
            unfold Audit.A3787s7.gvar Audit.A3787s7.bitAt
            rw [hf_add, testBit_flipBit, if_pos rfl,
                testBit_flipBit, if_pos rfl]
            unfold Audit.A3787s7.bitAt at hagree_km1
            cases hi_b : i.testBit (n - π (kmin i - 1)) <;>
              cases hj_b : (i + u').testBit (n - π (kmin i - 1)) <;> simp_all
          rw [h1, h2]; ring
        · have hpos : n - l ≠ b := by
            rcases hπkm1_mem with ⟨_, _⟩; omega
          have h1 : Audit.A3787s7.gvar n (f i) l = Audit.A3787s7.gvar n i l := by
            unfold Audit.A3787s7.gvar Audit.A3787s7.bitAt
            dsimp only [f]
            simp only [testBit_flipBit, show n - l ≠ n - π (kmin i - 1) from hpos, ↓reduceIte]
          have h2 : Audit.A3787s7.gvar n (f i + u') l = Audit.A3787s7.gvar n (i + u') l := by
            unfold Audit.A3787s7.gvar Audit.A3787s7.bitAt
            rw [hf_add]
            simp only [testBit_flipBit, show n - l ≠ n - π (kmin i - 1) from hpos, ↓reduceIte]
          rw [h1, h2]
      -- Quadratic part changes by q/2
      have hquad : ((q / 2 : ℕ) : ZMod q) * (∑ l ∈ Finset.Icc 1 (n - 1),
            (((Audit.A3787s7.gvar n (f i + u') (π l) * Audit.A3787s7.gvar n (f i + u') (π (l + 1))).val : ZMod q) -
            ((Audit.A3787s7.gvar n (f i) (π l) * Audit.A3787s7.gvar n (f i) (π (l + 1))).val : ZMod q))) =
          ((q / 2 : ℕ) : ZMod q) * (∑ l ∈ Finset.Icc 1 (n - 1),
            (((Audit.A3787s7.gvar n (i + u') (π l) * Audit.A3787s7.gvar n (i + u') (π (l + 1))).val : ZMod q) -
            ((Audit.A3787s7.gvar n i (π l) * Audit.A3787s7.gvar n i (π (l + 1))).val : ZMod q))) +
          ((q / 2 : ℕ) : ZMod q) := by
        have hkm1_icc : kmin i - 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [← Finset.add_sum_erase _ _ hkm1_icc, ← Finset.add_sum_erase _ _ hkm1_icc]
        have hrest : ∑ l ∈ (Finset.Icc 1 (n - 1)).erase (kmin i - 1),
            (((Audit.A3787s7.gvar n (f i + u') (π l) * Audit.A3787s7.gvar n (f i + u') (π (l + 1))).val : ZMod q) -
            ((Audit.A3787s7.gvar n (f i) (π l) * Audit.A3787s7.gvar n (f i) (π (l + 1))).val : ZMod q)) =
            ∑ l ∈ (Finset.Icc 1 (n - 1)).erase (kmin i - 1),
            (((Audit.A3787s7.gvar n (i + u') (π l) * Audit.A3787s7.gvar n (i + u') (π (l + 1))).val : ZMod q) -
            ((Audit.A3787s7.gvar n i (π l) * Audit.A3787s7.gvar n i (π (l + 1))).val : ZMod q)) := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [Finset.mem_erase, Finset.mem_Icc] at hl
          rcases hl with ⟨hl_ne, hl1, hln1⟩
          by_cases hl2 : l + 1 = kmin i - 1
          · have hl_agree := hkmin_min i hiS l hl1 (by omega)
            have hl1_agree : Audit.A3787s7.bitAt i (n - π (l + 1)) =
                Audit.A3787s7.bitAt (i + u') (n - π (l + 1)) := by
              rw [hl2]; exact hagree_km1
            have hπl_ne : π l ≠ π (kmin i - 1) := fun heq =>
              hl_ne (hπ.injOn ⟨hl1, by omega⟩ hkm1_mem heq)
            have hπl_mem := hπ.mapsTo ⟨hl1, by omega⟩
            have hpos_l : n - π l ≠ b := by rcases hπl_mem with ⟨_, _⟩; rcases hπkm1_mem with ⟨_, _⟩; omega
            have hfl_agree : Audit.A3787s7.gvar n (f i + u') (π l) = Audit.A3787s7.gvar n (f i) (π l) := by
              unfold Audit.A3787s7.gvar Audit.A3787s7.bitAt
              dsimp only [f]
              rw [hf_add]
              simp only [testBit_flipBit, show n - π l ≠ n - π (kmin i - 1) from hpos_l, ↓reduceIte]
              unfold Audit.A3787s7.bitAt at hl_agree
              have htb : i.testBit (n - π l) = (i + u').testBit (n - π l) := by
                cases h1 : i.testBit (n - π l) <;> cases h2 : (i + u').testBit (n - π l) <;> simp_all
              rw [htb]
            have hfl1_agree : Audit.A3787s7.gvar n (f i + u') (π (l + 1)) =
                Audit.A3787s7.gvar n (f i) (π (l + 1)) := by
              unfold Audit.A3787s7.gvar Audit.A3787s7.bitAt
              rw [hl2]
              dsimp only [f]
              rw [hf_add]
              simp only [testBit_flipBit, ↓reduceIte]
              unfold Audit.A3787s7.bitAt at hagree_km1
              have htb : i.testBit (n - π (kmin i - 1)) = (i + u').testBit (n - π (kmin i - 1)) := by
                cases h1 : i.testBit (n - π (kmin i - 1)) <;> cases h2 : (i + u').testBit (n - π (kmin i - 1)) <;> simp_all
              rw [htb]
            have hi_l : Audit.A3787s7.gvar n (i + u') (π l) = Audit.A3787s7.gvar n i (π l) := by
              unfold Audit.A3787s7.gvar; rw [hl_agree]
            have hi_l1 : Audit.A3787s7.gvar n (i + u') (π (l + 1)) = Audit.A3787s7.gvar n i (π (l + 1)) := by
              unfold Audit.A3787s7.gvar; rw [hl1_agree]
            rw [hfl_agree, hfl1_agree, hi_l, hi_l1]; ring
          · have hπl_ne : π l ≠ π (kmin i - 1) := fun heq =>
              hl_ne (hπ.injOn ⟨hl1, by omega⟩ hkm1_mem heq)
            have hπl1_ne : π (l + 1) ≠ π (kmin i - 1) := fun heq =>
              hl2 (hπ.injOn ⟨by omega, by omega⟩ hkm1_mem heq)
            have hπl_mem := hπ.mapsTo ⟨hl1, by omega⟩
            have hπl1_mem : π (l + 1) ∈ Set.Icc 1 n := hπ.mapsTo ⟨by omega, by omega⟩
            have hpos_l : n - π l ≠ b := by rcases hπl_mem with ⟨_, _⟩; rcases hπkm1_mem with ⟨_, _⟩; omega
            have hpos_l1 : n - π (l + 1) ≠ b := by dsimp only [b]; have hle1 : π (l + 1) ≤ n := hπl1_mem.2; have hle2 : π (kmin i - 1) ≤ n := hπkm1_mem.2; omega
            have g1 : Audit.A3787s7.gvar n (f i) (π l) = Audit.A3787s7.gvar n i (π l) := by
              unfold Audit.A3787s7.gvar Audit.A3787s7.bitAt
              dsimp only [f]
              simp only [testBit_flipBit, show n - π l ≠ n - π (kmin i - 1) from hpos_l, ↓reduceIte]
            have g2 : Audit.A3787s7.gvar n (f i + u') (π l) = Audit.A3787s7.gvar n (i + u') (π l) := by
              unfold Audit.A3787s7.gvar Audit.A3787s7.bitAt
              rw [hf_add]
              simp only [testBit_flipBit, show n - π l ≠ n - π (kmin i - 1) from hpos_l, ↓reduceIte]
            have g3 : Audit.A3787s7.gvar n (f i) (π (l + 1)) = Audit.A3787s7.gvar n i (π (l + 1)) := by
              unfold Audit.A3787s7.gvar Audit.A3787s7.bitAt
              dsimp only [f]
              simp only [testBit_flipBit, show n - π (l + 1) ≠ n - π (kmin i - 1) from hpos_l1, ↓reduceIte]
            have g4 : Audit.A3787s7.gvar n (f i + u') (π (l + 1)) = Audit.A3787s7.gvar n (i + u') (π (l + 1)) := by
              unfold Audit.A3787s7.gvar Audit.A3787s7.bitAt
              rw [hf_add]
              simp only [testBit_flipBit, show n - π (l + 1) ≠ n - π (kmin i - 1) from hpos_l1, ↓reduceIte]
            rw [g1, g2, g3, g4]
        have hterm_km1 : ((q / 2 : ℕ) : ZMod q) * (
            (((Audit.A3787s7.gvar n (f i + u') (π (kmin i - 1)) *
              Audit.A3787s7.gvar n (f i + u') (π (kmin i - 1 + 1))).val : ZMod q) -
            ((Audit.A3787s7.gvar n (f i) (π (kmin i - 1)) *
              Audit.A3787s7.gvar n (f i) (π (kmin i - 1 + 1))).val : ZMod q)) -
            (((Audit.A3787s7.gvar n (i + u') (π (kmin i - 1)) *
              Audit.A3787s7.gvar n (i + u') (π (kmin i - 1 + 1))).val : ZMod q) -
            ((Audit.A3787s7.gvar n i (π (kmin i - 1)) *
              Audit.A3787s7.gvar n i (π (kmin i - 1 + 1))).val : ZMod q))) =
            ((q / 2 : ℕ) : ZMod q) := by
          have hk_add : kmin i - 1 + 1 = kmin i := by omega
          rw [hk_add]
          have hπk_ne : π (kmin i) ≠ π (kmin i - 1) := fun heq =>
            (by omega : kmin i ≠ kmin i - 1) (hπ.injOn ⟨hk1, hkn⟩ hkm1_mem heq)
          have hπk_mem := hπ.mapsTo ⟨hk1, hkn⟩
          have hpos_k : n - π (kmin i) ≠ b := by rcases hπk_mem with ⟨_, _⟩; rcases hπkm1_mem with ⟨_, _⟩; omega
          have hdiff_pm1 : (((Audit.A3787s7.gvar n (f i + u') (π (kmin i - 1)) *
              Audit.A3787s7.gvar n (f i + u') (π (kmin i))).val : ZMod q) -
            ((Audit.A3787s7.gvar n (f i) (π (kmin i - 1)) *
              Audit.A3787s7.gvar n (f i) (π (kmin i))).val : ZMod q)) -
            (((Audit.A3787s7.gvar n (i + u') (π (kmin i - 1)) *
              Audit.A3787s7.gvar n (i + u') (π (kmin i))).val : ZMod q) -
            ((Audit.A3787s7.gvar n i (π (kmin i - 1)) *
              Audit.A3787s7.gvar n i (π (kmin i))).val : ZMod q)) = 1 ∨
            (((Audit.A3787s7.gvar n (f i + u') (π (kmin i - 1)) *
              Audit.A3787s7.gvar n (f i + u') (π (kmin i))).val : ZMod q) -
            ((Audit.A3787s7.gvar n (f i) (π (kmin i - 1)) *
              Audit.A3787s7.gvar n (f i) (π (kmin i))).val : ZMod q)) -
            (((Audit.A3787s7.gvar n (i + u') (π (kmin i - 1)) *
              Audit.A3787s7.gvar n (i + u') (π (kmin i))).val : ZMod q) -
            ((Audit.A3787s7.gvar n i (π (kmin i - 1)) *
              Audit.A3787s7.gvar n i (π (kmin i))).val : ZMod q)) = -1 := by
            unfold Audit.A3787s7.gvar
            unfold Audit.A3787s7.bitAt at hagree_km1 hdiffk ⊢
            dsimp only [f]
            rw [hf_add]
            simp only [testBit_flipBit, show n - π (kmin i) ≠ n - π (kmin i - 1) from hpos_k, ↓reduceIte]
            dsimp only [b] at *
            cases h1 : i.testBit (n - π (kmin i - 1)) <;> cases h2 : (i + u').testBit (n - π (kmin i - 1)) <;>
              cases h3 : i.testBit (n - π (kmin i)) <;> cases h4 : (i + u').testBit (n - π (kmin i)) <;>
              simp_all [ZMod.val_one, ZMod.val_zero]
          rcases hdiff_pm1 with h | h
          · rw [h, mul_one]
          · rw [h]; ring_nf; exact half_neg_eq_half hq2
        rw [hrest]
        linear_combination hterm_km1
      have hc_eq : c (f i + u') - c (f i) = (c (i + u') - c i) + ((q / 2 : ℕ) : ZMod q) := by
        dsimp [c]
        have hq_sub : ((q / 2 : ℕ) : ZMod q) * ∑ l ∈ Finset.Icc 1 (n - 1),
              ((Audit.A3787s7.gvar n (f i + u') (π l) * Audit.A3787s7.gvar n (f i + u') (π (l + 1))).val : ZMod q) -
            ((q / 2 : ℕ) : ZMod q) * ∑ l ∈ Finset.Icc 1 (n - 1),
              ((Audit.A3787s7.gvar n (f i) (π l) * Audit.A3787s7.gvar n (f i) (π (l + 1))).val : ZMod q) =
            ((q / 2 : ℕ) : ZMod q) * ∑ l ∈ Finset.Icc 1 (n - 1),
              (((Audit.A3787s7.gvar n (f i + u') (π l) * Audit.A3787s7.gvar n (f i + u') (π (l + 1))).val : ZMod q) -
              ((Audit.A3787s7.gvar n (f i) (π l) * Audit.A3787s7.gvar n (f i) (π (l + 1))).val : ZMod q)) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
        have hq_sub2 : ((q / 2 : ℕ) : ZMod q) * ∑ l ∈ Finset.Icc 1 (n - 1),
              ((Audit.A3787s7.gvar n (i + u') (π l) * Audit.A3787s7.gvar n (i + u') (π (l + 1))).val : ZMod q) -
            ((q / 2 : ℕ) : ZMod q) * ∑ l ∈ Finset.Icc 1 (n - 1),
              ((Audit.A3787s7.gvar n i (π l) * Audit.A3787s7.gvar n i (π (l + 1))).val : ZMod q) =
            ((q / 2 : ℕ) : ZMod q) * ∑ l ∈ Finset.Icc 1 (n - 1),
              (((Audit.A3787s7.gvar n (i + u') (π l) * Audit.A3787s7.gvar n (i + u') (π (l + 1))).val : ZMod q) -
              ((Audit.A3787s7.gvar n i (π l) * Audit.A3787s7.gvar n i (π (l + 1))).val : ZMod q)) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
        have hstep : c (f i + u') - c (f i) =
            (((q / 2 : ℕ) : ZMod q) * ∑ l ∈ Finset.Icc 1 (n - 1),
              ((Audit.A3787s7.gvar n (f i + u') (π l) * Audit.A3787s7.gvar n (f i + u') (π (l + 1))).val : ZMod q) -
            ((q / 2 : ℕ) : ZMod q) * ∑ l ∈ Finset.Icc 1 (n - 1),
              ((Audit.A3787s7.gvar n (f i) (π l) * Audit.A3787s7.gvar n (f i) (π (l + 1))).val : ZMod q)) +
            ((∑ l ∈ Finset.Icc 1 n, vv l * ((Audit.A3787s7.gvar n (f i + u') l).val : ZMod q)) -
            (∑ l ∈ Finset.Icc 1 n, vv l * ((Audit.A3787s7.gvar n (f i) l).val : ZMod q))) := by ring
        rw [hstep, hq_sub, hquad, hlin, ← hq_sub2]
        ring
      have hd_pi1_i : Audit.A3787s7.gvar n (i + u') (π 1) = Audit.A3787s7.gvar n i (π 1) := by
        unfold Audit.A3787s7.gvar
        rw [hkmin_min i hiS 1 le_rfl (by omega)]
      have hd_pi1_fi : Audit.A3787s7.gvar n (f i + u') (π 1) = Audit.A3787s7.gvar n (f i) (π 1) := by
        by_cases h1b : 1 = kmin i - 1
        · unfold Audit.A3787s7.gvar Audit.A3787s7.bitAt
          dsimp only [f]
          rw [hf_add]
          simp only [testBit_flipBit, ↓reduceIte, ← h1b]
          unfold Audit.A3787s7.bitAt at hagree_km1
          rw [← h1b] at hagree_km1
          have htb : i.testBit (n - π 1) = (i + u').testBit (n - π 1) := by
            cases h1 : i.testBit (n - π 1) <;> cases h2 : (i + u').testBit (n - π 1) <;> simp [h1, h2] at hagree_km1 ⊢ <;> contradiction
          rw [htb]
        · have hπ1_ne : π 1 ≠ π (kmin i - 1) := fun heq =>
            h1b (hπ.injOn ⟨le_rfl, by omega⟩ hkm1_mem heq)
          have hπ1_mem := hπ.mapsTo ⟨le_rfl, by omega⟩
          have hpos1 : n - π 1 ≠ b := by dsimp only [b]; rcases hπ1_mem with ⟨_, _⟩; rcases hπkm1_mem with ⟨_, _⟩; omega
          unfold Audit.A3787s7.gvar Audit.A3787s7.bitAt
          dsimp only [f]
          rw [hf_add]
          simp only [testBit_flipBit, show n - π 1 ≠ n - π (kmin i - 1) from hpos1, ↓reduceIte]
          unfold Audit.A3787s7.gvar Audit.A3787s7.bitAt at hd_pi1_i
          have htb : i.testBit (n - π 1) = (i + u').testBit (n - π 1) := by
            cases h1 : i.testBit (n - π 1) <;> cases h2 : (i + u').testBit (n - π 1) <;> simp [h1, h2] at hd_pi1_i ⊢ <;> contradiction
          rw [htb]
      have hd_eq : d (f i + u') - d (f i) = (d (i + u') - d i) + ((q / 2 : ℕ) : ZMod q) := by
        dsimp [d]
        rw [hd_pi1_i, hd_pi1_fi]
        linear_combination hc_eq
      exact ⟨hc_eq, hd_eq⟩
    -- Conclude ∑ i ∈ S2, g i = 0 from 2 * ∑ i ∈ S2, g i = 0
    let term : ℕ → ℂ := fun i =>
      Audit.A3787s7.ξq q ^ (c (i + u') - c i).val + Audit.A3787s7.ξq q ^ (d (i + u') - d i).val
    have hsum_f : ∑ i ∈ S2, term (f i) = ∑ i ∈ S2, term i := by
      apply Finset.sum_bij (fun i _ => f i)
      · exact fun i hi => (hf_props i hi).1
      · intro i₁ hi₁ i₂ hi₂ heq
        have := congrArg f heq
        rwa [hf_invol i₁ hi₁, hf_invol i₂ hi₂] at this
      · intro y hy
        exact ⟨f y, (hf_props y hy).1, hf_invol y hy⟩
      · intro _ _; rfl
    have hdouble : ∑ i ∈ S2, term i + ∑ i ∈ S2, term i = 0 := by
      conv_rhs => skip
      calc ∑ i ∈ S2, term i + ∑ i ∈ S2, term i
        _ = ∑ i ∈ S2, term i + ∑ i ∈ S2, term (f i) := by rw [hsum_f]
        _ = ∑ i ∈ S2, (term i + term (f i)) := by rw [← Finset.sum_add_distrib]
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          obtain ⟨hc_eq, hd_eq⟩ := hf_val i hi
          dsimp [term]
          rw [hc_eq, hd_eq, ξq_pow_zmod_add hq, ξq_pow_zmod_add hq, ξq_pow_half hq hq2]
          ring
    have h2 : (2 : ℂ) * ∑ i ∈ S2, term i = 0 := by
      rw [two_mul]; exact hdouble
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem solution : Audit.A3787.claim_7 ↔ Audit.A3787s7.claim_1 := by
  constructor
  · intro H7 q m n t' v hq hq2 hn hvt htm π1 π2 dα p vv hπ1 hπ2 hdα hp
      L1 Z1 a b c d _ hZCP s t
    let π₁ := permOfBijOn hπ1
    let π₂ := permOfBijOn hπ2
    let dα' : ℕ → ZMod 2 := fun α => (dα α : ZMod 2)
    let p' : ℕ → ZMod 2 := fun k => (p k : ZMod 2)
    have hL1 : L1 = 2 ^ (m - 1) + ∑ α ∈ Finset.Icc (t' + 1) (m - 1), (dα' α).val * 2 ^ (α - 1) + 2 ^ v := by
      dsimp [L1, dα']
      congr 1; congr 1
      apply Finset.sum_congr rfl
      intro α hα
      have hlt : dα α < 2 := Finset.mem_range.mp (hdα α)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hZ1 : Z1 = 2 ^ (t' - 1) + 2 ^ v := rfl
    have ha : ∀ i : Fin L1, a i.val =
        ∑ k ∈ Finset.Icc 1 (t' - 1),
            (Audit.A3787.bit m i.val (Audit.A3787.permAt π₁ k) : ZMod 2) *
            (Audit.A3787.bit m i.val (Audit.A3787.permAt π₁ (k + 1)) : ZMod 2)
          + ∑ k ∈ Finset.Icc 1 m, p' k * (Audit.A3787.bit m i.val k : ZMod 2) + p' 0 := by
      intro i
      dsimp [a, p']
      congr 1; congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [permAt_permOfBijOn hπ1 ⟨hk.1, by omega⟩,
            permAt_permOfBijOn hπ1 ⟨by omega, by omega⟩,
            ivar_eq_bit, ivar_eq_bit]
      · apply Finset.sum_congr rfl
        intro k hk
        rw [ivar_eq_bit]
    have hb : ∀ i : Fin L1, b i.val = a i.val + (Audit.A3787.bit m i.val (Audit.A3787.permAt π₁ 1) : ZMod 2) := by
      intro i
      dsimp [b]
      rw [permAt_permOfBijOn hπ1 ⟨le_rfl, by omega⟩, ivar_eq_bit]
    have hc : ∀ g : Fin (2 ^ n), c g.val =
        Audit.A3787.half q * ∑ l ∈ Finset.Icc 1 (n - 1),
            (Audit.A3787.bit n g.val (Audit.A3787.permAt π₂ l) : ZMod q) *
            (Audit.A3787.bit n g.val (Audit.A3787.permAt π₂ (l + 1)) : ZMod q)
          + ∑ l ∈ Finset.Icc 1 n, vv l * (Audit.A3787.bit n g.val l : ZMod q) + vv 0 := by
      intro g
      dsimp [c, Audit.A3787.half]
      congr 1; congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro l hl
        rw [Finset.mem_Icc] at hl
        rw [permAt_permOfBijOn hπ2 ⟨hl.1, by omega⟩,
            permAt_permOfBijOn hπ2 ⟨by omega, by omega⟩,
            gvar_eq_bit, gvar_eq_bit]
        have hb1 : Audit.A3787.bit n g.val (π2 l) < 2 := Nat.mod_lt _ (by norm_num)
        have hb2 : Audit.A3787.bit n g.val (π2 (l + 1)) < 2 := Nat.mod_lt _ (by norm_num)
        rw [zmod2_mul_val _ _ hb1 hb2, Nat.cast_mul]
      · apply Finset.sum_congr rfl
        intro l _
        rw [gvar_eq_bit, ZMod.val_natCast, bit_mod_two]
    have hd : ∀ g : Fin (2 ^ n), d g.val = c g.val + Audit.A3787.half q * (Audit.A3787.bit n g.val (Audit.A3787.permAt π₂ 1) : ZMod q) := by
      intro g
      dsimp [d, Audit.A3787.half]
      rw [permAt_permOfBijOn hπ2 ⟨le_rfl, hn⟩, gvar_eq_bit, ZMod.val_natCast,
          bit_mod_two _ _ _]
    have hzcp7 : Audit.A3787.IsZCP L1 Z1 (fun i => Audit.A3787.xi 2 (a i.val)) (fun i => Audit.A3787.xi 2 (b i.val)) := by
      rw [isZCP_iff_isZCP1 (A' := Audit.A3787s7.seqξ 2 L1 a) (B' := Audit.A3787s7.seqξ 2 L1 b)]
      · exact hZCP
      · intro i; simp [Audit.A3787s7.seqξ, i.isLt, xi_eq_xiq_pow]
      · intro i; simp [Audit.A3787s7.seqξ, i.isLt, xi_eq_xiq_pow]
    have hres := H7 q n m t' v hq hq2 hn hvt htm dα' L1 Z1 hL1 hZ1 π₁ π₂ p' vv
      (fun i => a i.val) (fun i => b i.val) (fun g => c g.val) (fun g => d g.val)
      ha hb hc hd hzcp7
    have hs_eq : ∀ (g i : ℕ), Audit.A3787.sL5 q n m t' π₁ π₂ p' vv g i = s g i := by
      intro g i
      dsimp [Audit.A3787.sL5, Audit.A3787.half, s, p']
      have hp0 : ((p 0 : ZMod 2).val : ZMod q) = (p 0 : ZMod q) := by
        have hlt : p 0 < 2 := Finset.mem_range.mp (hp 0 (by omega))
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [hp0]
      congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro l hl
        rw [Finset.mem_Icc] at hl
        rw [permAt_permOfBijOn hπ2 ⟨hl.1, by omega⟩,
            permAt_permOfBijOn hπ2 ⟨by omega, by omega⟩,
            gvar_eq_bit, gvar_eq_bit]
        rw [zmod2_mul_val _ _ (bit_lt_two _ _ _) (bit_lt_two _ _ _), Nat.cast_mul]
      · apply Finset.sum_congr rfl
        intro l _
        rw [permAt_permOfBijOn hπ1 ⟨le_rfl, by omega⟩, ivar_eq_bit, gvar_eq_bit,
            ZMod.val_natCast, bit_mod_two,
            ZMod.val_natCast, bit_mod_two]
      · rw [permAt_permOfBijOn hπ2 ⟨hn, le_rfl⟩, permAt_permOfBijOn hπ1 ⟨le_rfl, by omega⟩,
            gvar_eq_bit, ivar_eq_bit,
            ZMod.val_natCast, bit_mod_two,
            ZMod.val_natCast, bit_mod_two]
        ring
      · congr 1
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [permAt_permOfBijOn hπ1 ⟨hk.1, by omega⟩,
            permAt_permOfBijOn hπ1 ⟨by omega, by omega⟩,
            ivar_eq_bit, ivar_eq_bit]
        rw [zmod2_mul_val _ _ (bit_lt_two _ _ _) (bit_lt_two _ _ _), Nat.cast_mul]
      · rw [permAt_permOfBijOn hπ1 ⟨le_rfl, by omega⟩, ivar_eq_bit,
            ZMod.val_natCast, bit_mod_two]
      · apply Finset.sum_congr rfl
        intro k hk
        simp only [ivar_eq_bit, ZMod.val_natCast, bit_mod_two]
        have hmul := half_mul_natCast_mod_two hq2 (p k)
        calc ((q / 2 : ℕ) : ZMod q) * ((p k % 2 : ℕ) : ZMod q) * (Audit.A3787.bit m i k : ZMod q)
          _ = (((q / 2 : ℕ) : ZMod q) * (p k : ZMod q)) * (Audit.A3787.bit m i k : ZMod q) := by
            rw [hmul]
    rw [← isZCAP_iff_isZCAP2 (C' := Audit.A3787s7.arrξ q (2 ^ n) L1 s) (D' := Audit.A3787s7.arrξ q (2 ^ n) L1 t)]
    · exact hres
    · intro g i
      simp only [Audit.A3787s7.arrξ, g.isLt, i.isLt, and_self, ↓reduceIte, hs_eq, xi_eq_xiq_pow]
    · intro g i
      simp only [Audit.A3787s7.arrξ, g.isLt, i.isLt, and_self, ↓reduceIte, t, hs_eq,
        π₂, permAt_permOfBijOn hπ2 ⟨le_rfl, hn⟩, gvar_eq_bit,
        ZMod.val_natCast, bit_mod_two,
        Audit.A3787.half, xi_eq_xiq_pow]
  · intro H1 q n m t' v hq hq2 hn hvt htm dα L1 Z1 hL1 hZ1 π₁ π₂ p vv a b c d ha hb hc hd hzcp
    have hn' : 0 < n := by omega
    let π1 := Audit.A3787.permAt π₁
    let π2 := Audit.A3787.permAt π₂
    let dα' : ℕ → ℕ := fun α => (dα α).val
    let p' : ℕ → ℕ := fun k => (p k).val
    have hdα' : ∀ α : ℕ, dα' α ∈ Finset.range 2 := fun α => Finset.mem_range.mpr (ZMod.val_lt _)
    have hp' : ∀ k : ℕ, k < m → p' k ∈ Finset.range 2 := fun k _ => Finset.mem_range.mpr (ZMod.val_lt _)
    have hL1' : L1 = 2 ^ (m - 1) + ∑ α ∈ Finset.Icc (t' + 1) (m - 1), dα' α * 2 ^ (α - 1) + 2 ^ v := hL1
    let a' : ℕ → ZMod 2 := fun i =>
      (∑ k ∈ Finset.Icc 1 (t' - 1), Audit.A3787s7.ivar m i (π1 k) * Audit.A3787s7.ivar m i (π1 (k + 1)))
        + (∑ k ∈ Finset.Icc 1 m, (p' k : ZMod 2) * Audit.A3787s7.ivar m i k) + (p' 0 : ZMod 2)
    let b' : ℕ → ZMod 2 := fun i => a' i + Audit.A3787s7.ivar m i (π1 1)
    let c' : ℕ → ZMod q := fun g =>
      ((q / 2 : ℕ) : ZMod q) * (∑ l ∈ Finset.Icc 1 (n - 1),
        ((Audit.A3787s7.gvar n g (π2 l) * Audit.A3787s7.gvar n g (π2 (l + 1))).val : ZMod q))
        + (∑ l ∈ Finset.Icc 1 n, vv l * (Audit.A3787s7.gvar n g l).val) + vv 0
    let d' : ℕ → ZMod q := fun g => c' g + ((q / 2 : ℕ) : ZMod q) * (Audit.A3787s7.gvar n g (π2 1)).val
    have ha_eq : ∀ i : Fin L1, a i = a' i.val := by
      intro i
      rw [ha i]
      dsimp [a', p', π1]
      simp only [ivar_eq_bit, ZMod.natCast_val, ZMod.cast_id']
      rfl
    have hb_eq : ∀ i : Fin L1, b i = b' i.val := by
      intro i
      rw [hb i, ha_eq i]
      dsimp [b', π1]
      rw [ivar_eq_bit]
    have hzcp1 : Audit.A3787s7.IsZCP1 L1 Z1 (Audit.A3787s7.seqξ 2 L1 a') (Audit.A3787s7.seqξ 2 L1 b') := by
      rw [← isZCP_iff_isZCP1 (A := fun i => Audit.A3787.xi 2 (a i)) (B := fun i => Audit.A3787.xi 2 (b i))]
      · exact hzcp
      · intro i; simp [Audit.A3787s7.seqξ, i.isLt, xi_eq_xiq_pow, ha_eq]
      · intro i; simp [Audit.A3787s7.seqξ, i.isLt, xi_eq_xiq_pow, hb_eq]
    have hgdj := gdj_isZCP1 q n hq hq2 hn' π2 vv (permAt_bijOn π₂)
    have hres := H1 q m n t' v hq hq2 hn' hvt htm π1 π2 dα' p' vv
      (permAt_bijOn π₁) (permAt_bijOn π₂) hdα' hp'
    rw [← hL1', ← hZ1] at hres
    have hres' := hres hgdj hzcp1
    rw [isZCAP_iff_isZCAP2]
    · exact hres'
    · intro g i
      simp only [Audit.A3787s7.arrξ, g.isLt, i.isLt, and_self, ↓reduceIte, xi_eq_xiq_pow]
      congr 1; congr 1
      dsimp [Audit.A3787.sL5, Audit.A3787.half, π1, π2, p']
      simp only [ivar_eq_bit, gvar_eq_bit, ZMod.val_natCast, bit_mod_two]
      simp only [mul_assoc]
      congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
      · congr 1; apply Finset.sum_congr rfl; intro l _
        rw [zmod2_mul_val _ _ (bit_lt_two _ _ _) (bit_lt_two _ _ _), Nat.cast_mul]
      · congr 1; apply Finset.sum_congr rfl; intro k _
        rw [zmod2_mul_val _ _ (bit_lt_two _ _ _) (bit_lt_two _ _ _), Nat.cast_mul]
    · intro g i
      simp only [Audit.A3787s7.arrξ, g.isLt, i.isLt, and_self, ↓reduceIte, xi_eq_xiq_pow]
      congr 1; congr 1
      dsimp [Audit.A3787.sL5, Audit.A3787.half, π1, π2, p']
      simp only [ivar_eq_bit, gvar_eq_bit, ZMod.val_natCast, bit_mod_two]
      congr 1
      simp only [mul_assoc]
      congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
      · congr 1; apply Finset.sum_congr rfl; intro l _
        rw [zmod2_mul_val _ _ (bit_lt_two _ _ _) (bit_lt_two _ _ _), Nat.cast_mul]
      · congr 1; apply Finset.sum_congr rfl; intro k _
        rw [zmod2_mul_val _ _ (bit_lt_two _ _ _) (bit_lt_two _ _ _), Nat.cast_mul]

-- tTab9

end Sub.S3787s7
