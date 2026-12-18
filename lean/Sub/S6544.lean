import Audit.A2582

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6544

open Audit.A2582
open scoped BigOperators

-- ============================================================
-- Part 1: Additive Character e_q(z) = ξ_q^{z.val} and Orthogonality
-- ============================================================

private noncomputable def eChar (q : ℕ) (z : ZMod q) : ℂ :=
  (xi q) ^ z.val

private lemma eChar_zero (q : ℕ) : eChar q 0 = 1 := by
  simp [eChar]

private lemma eChar_natCast {q : ℕ} (hq : 0 < q) (n : ℕ) :
    eChar q (n : ZMod q) = (xi q) ^ n := by
  have : NeZero q := ⟨hq.ne'⟩
  unfold eChar
  rw [ZMod.val_natCast]
  have hdiv := Nat.div_add_mod n q
  conv_rhs => rw [← hdiv, pow_add, pow_mul, aux_xi_pow hq.ne', one_pow, one_mul]

private lemma eChar_add {q : ℕ} (hq : 0 < q) (a b : ZMod q) :
    eChar q (a + b) = eChar q a * eChar q b := by
  have : NeZero q := ⟨hq.ne'⟩
  have hcast : a + b = ((a.val + b.val : ℕ) : ZMod q) := by
    push_cast; simp
  rw [hcast, eChar_natCast hq, pow_add]
  rfl

private lemma eChar_nsmul {q : ℕ} (hq : 0 < q) (n : ℕ) (a : ZMod q) :
    eChar q ((n : ZMod q) * a) = (eChar q a) ^ n := by
  induction n with
  | zero => simp [eChar_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, eChar_add hq, ih, pow_succ]

private lemma eChar_ne_one {q : ℕ} (hq : 2 ≤ q) (u : ZMod q) (hu : u ≠ 0) :
    eChar q u ≠ 1 := by
  have : NeZero q := ⟨by omega⟩
  have hval_pos : 0 < u.val := by
    by_contra h0
    have hzero : u.val = 0 := by omega
    exact hu (by rw [← ZMod.natCast_zmod_val u, hzero, Nat.cast_zero])
  have hval_lt : u.val < q := ZMod.val_lt u
  unfold eChar xi
  rw [← Complex.exp_nat_mul]
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hfrac : ((u.val : ℂ) / (q : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    calc ((u.val : ℂ) / (q : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)
        = (u.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ)) := by ring
      _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
  have heqC : (u.val : ℂ) / (q : ℂ) = (k : ℂ) := mul_right_cancel₀ h2piI hfrac
  have heqR : (u.val : ℝ) / (q : ℝ) = (k : ℝ) := by
    have hcast : (((u.val : ℝ) / (q : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
      push_cast; exact heqC
    exact Complex.ofReal_injective hcast
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : (0 : ℝ) < (k : ℝ) := by
    rw [← heqR]; exact div_pos (Nat.cast_pos.mpr hval_pos) hqR
  have hlt1 : (k : ℝ) < 1 := by
    rw [← heqR, div_lt_one hqR]; exact_mod_cast hval_lt
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (show (0 : ℤ) < k by exact_mod_cast hpos)
  have hk0 : k < 1 := by exact_mod_cast hlt1
  omega

private lemma sum_eChar_mul_eq_zero {q : ℕ} (hq : 2 ≤ q) (u : ZMod q) (hu : u ≠ 0) :
    ∑ r : Fin q, eChar q ((r.val : ZMod q) * u) = 0 := by
  have hq0 : 0 < q := by omega
  have hrew : ∑ r : Fin q, eChar q ((r.val : ZMod q) * u) = ∑ r ∈ Finset.range q, (eChar q u) ^ r := by
    rw [Fin.sum_univ_eq_sum_range (fun r => eChar q ((r : ZMod q) * u))]
    apply Finset.sum_congr rfl
    intro r _
    exact eChar_nsmul hq0 r u
  rw [hrew]
  have hne : eChar q u - 1 ≠ 0 := sub_ne_zero.mpr (eChar_ne_one hq u hu)
  have hpow : (eChar q u) ^ q = 1 := by
    unfold eChar
    rw [← pow_mul, mul_comm, pow_mul, aux_xi_pow hq0.ne', one_pow]
  have hgeom := mul_geom_sum (eChar q u) q
  rw [hpow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_left hne

-- ============================================================
-- Part 2: Base-q Digit Manipulation Helpers
-- ============================================================

private def setDigit (q a i r : ℕ) : ℕ :=
  i - digit q a i * q ^ a + r * q ^ a

private lemma digit_mul_pow_le (q a i : ℕ) : digit q a i * q ^ a ≤ i := by
  calc digit q a i * q ^ a
      ≤ (i / q ^ a) * q ^ a := Nat.mul_le_mul_right _ (Nat.mod_le _ _)
    _ ≤ i := Nat.div_mul_le_self i (q ^ a)

private lemma nat_base_decomp (q a i : ℕ) :
    i = i % q ^ a + digit q a i * q ^ a + (i / q ^ (a + 1)) * q ^ (a + 1) := by
  have h1 : i = i % q ^ a + (i / q ^ a) * q ^ a := by
    rw [mul_comm]; exact (Nat.mod_add_div i (q ^ a)).symm
  have h2 : i / q ^ a = digit q a i + (i / q ^ (a + 1)) * q := by
    unfold digit
    rw [pow_succ, ← Nat.div_div_eq_div_mul, mul_comm (i / q ^ a / q) q]
    exact (Nat.mod_add_div (i / q ^ a) q).symm
  calc i = i % q ^ a + (digit q a i + (i / q ^ (a + 1)) * q) * q ^ a := by rw [← h2]; exact h1
    _ = i % q ^ a + digit q a i * q ^ a + (i / q ^ (a + 1)) * q ^ (a + 1) := by
        rw [add_mul, mul_assoc, ← pow_succ', add_assoc]

private lemma digit_lt_q {q : ℕ} (hq : 0 < q) (k i : ℕ) : digit q k i < q :=
  Nat.mod_lt _ hq

private lemma setDigit_decomp (q a i r : ℕ) :
    setDigit q a i r = i % q ^ a + r * q ^ a + (i / q ^ (a + 1)) * q ^ (a + 1) := by
  unfold setDigit
  have hsub : i - digit q a i * q ^ a = i % q ^ a + (i / q ^ (a + 1)) * q ^ (a + 1) := by
    apply Nat.sub_eq_of_eq_add
    calc i = i % q ^ a + digit q a i * q ^ a + (i / q ^ (a + 1)) * q ^ (a + 1) := nat_base_decomp q a i
      _ = i % q ^ a + (i / q ^ (a + 1)) * q ^ (a + 1) + digit q a i * q ^ a := by ring
  rw [hsub]; ring

private lemma setDigit_lt {q m a i r : ℕ} (hq : 2 ≤ q) (ha : a < m) (hi : i < q ^ m) (hr : r < q) :
    setDigit q a i r < q ^ m := by
  rw [setDigit_decomp]
  have hqa_pos : 0 < q ^ a := pow_pos (by omega) a
  have hlow : i % q ^ a < q ^ a := Nat.mod_lt i hqa_pos
  have h1 : i % q ^ a + r * q ^ a < q ^ (a + 1) := by
    have hr1 : r + 1 ≤ q := hr
    calc i % q ^ a + r * q ^ a < q ^ a + r * q ^ a := Nat.add_lt_add_right hlow _
      _ = (r + 1) * q ^ a := by ring
      _ ≤ q * q ^ a := Nat.mul_le_mul_right _ hr1
      _ = q ^ (a + 1) := by rw [pow_succ']
  have hqpow : q ^ m = q ^ (m - (a + 1)) * q ^ (a + 1) := by
    rw [← pow_add, Nat.sub_add_cancel ha]
  have hhigh : i / q ^ (a + 1) < q ^ (m - (a + 1)) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) (a + 1)), ← hqpow]
    exact hi
  have hhigh1 : i / q ^ (a + 1) + 1 ≤ q ^ (m - (a + 1)) := hhigh
  calc i % q ^ a + r * q ^ a + (i / q ^ (a + 1)) * q ^ (a + 1)
      < q ^ (a + 1) + (i / q ^ (a + 1)) * q ^ (a + 1) := Nat.add_lt_add_right h1 _
    _ = (i / q ^ (a + 1) + 1) * q ^ (a + 1) := by ring
    _ ≤ q ^ (m - (a + 1)) * q ^ (a + 1) := Nat.mul_le_mul_right _ hhigh1
    _ = q ^ m := hqpow.symm

private lemma digit_setDigit_eq {q a i r : ℕ} (hq : 2 ≤ q) (hr : r < q) :
    digit q a (setDigit q a i r) = r := by
  rw [setDigit_decomp]
  unfold digit
  have hqa_pos : 0 < q ^ a := pow_pos (by omega) a
  have hlow : i % q ^ a < q ^ a := Nat.mod_lt i hqa_pos
  have hrewrite : i % q ^ a + r * q ^ a + (i / q ^ (a + 1)) * q ^ (a + 1) =
      i % q ^ a + (r + (i / q ^ (a + 1)) * q) * q ^ a := by
    rw [pow_succ']; ring
  rw [hrewrite, Nat.add_mul_div_right _ _ hqa_pos, Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private lemma digit_setDigit_ne {q a k i r : ℕ} (hq : 2 ≤ q) (hr : r < q) (hne : k ≠ a) :
    digit q k (setDigit q a i r) = digit q k i := by
  have hqa_pos : 0 < q ^ a := pow_pos (by omega) a
  have hlow : i % q ^ a < q ^ a := Nat.mod_lt i hqa_pos
  have hmid : i % q ^ a + r * q ^ a < q ^ (a + 1) := by
    calc i % q ^ a + r * q ^ a < q ^ a + r * q ^ a := Nat.add_lt_add_right hlow _
      _ = (r + 1) * q ^ a := by ring
      _ ≤ q * q ^ a := Nat.mul_le_mul_right _ hr
      _ = q ^ (a + 1) := by rw [pow_succ']
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · -- k < a: mod q^(k+1) is unchanged
    have hdiv_pow : q ^ (k + 1) ∣ q ^ a := pow_dvd_pow q hlt
    obtain ⟨c, hc⟩ := hdiv_pow
    have hmod_eq : setDigit q a i r % q ^ (k + 1) = i % q ^ (k + 1) := by
      rw [setDigit_decomp]
      conv_rhs => rw [nat_base_decomp q a i]
      have h1 : ∀ u : ℕ, (i % q ^ a + u * q ^ a + (i / q ^ (a + 1)) * q ^ (a + 1)) % q ^ (k + 1) =
          (i % q ^ a) % q ^ (k + 1) := by
        intro u
        have hrew : i % q ^ a + u * q ^ a + (i / q ^ (a + 1)) * q ^ (a + 1) =
            i % q ^ a + (u * c + (i / q ^ (a + 1)) * q * c) * q ^ (k + 1) := by
          rw [pow_succ', hc]; ring
        rw [hrew, Nat.add_mul_mod_self_right]
      rw [h1 r, h1 (digit q a i)]
    have hdigit_mod : ∀ x : ℕ, digit q k x = (x % q ^ (k + 1)) / q ^ k := by
      intro x
      unfold digit
      rw [pow_succ, Nat.mod_mul_right_div_self]
    rw [hdigit_mod, hdigit_mod, hmod_eq]
  · -- a < k: div q^(a+1) is unchanged
    have hdiv_eq : setDigit q a i r / q ^ (a + 1) = i / q ^ (a + 1) := by
      rw [setDigit_decomp, Nat.add_mul_div_right _ _ (pow_pos (by omega) (a + 1)),
        Nat.div_eq_of_lt hmid, zero_add]
    have hpow_k : q ^ k = q ^ (a + 1) * q ^ (k - (a + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hgt]
    unfold digit
    rw [hpow_k, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq]

private lemma setDigit_add {q a i t r : ℕ} (heq : digit q a i = digit q a (i + t)) :
    setDigit q a (i + t) r = setDigit q a i r + t := by
  unfold setDigit
  rw [← heq]
  have hle := digit_mul_pow_le q a i
  omega

private lemma setDigit_setDigit {q a i r₁ r₂ : ℕ} (hq : 2 ≤ q) (hr₁ : r₁ < q) :
    setDigit q a (setDigit q a i r₁) r₂ = setDigit q a i r₂ := by
  have hd := digit_setDigit_eq (a := a) (i := i) hq hr₁
  change setDigit q a i r₁ - digit q a (setDigit q a i r₁) * q ^ a + r₂ * q ^ a = setDigit q a i r₂
  rw [hd]
  unfold setDigit
  have hle := digit_mul_pow_le q a i
  omega

private lemma eq_of_digits_eq {q m i j : ℕ} (hq : 2 ≤ q) (hi : i < q ^ m) (hj : j < q ^ m)
    (h : ∀ k < m, digit q k i = digit q k j) : i = j := by
  induction m generalizing i j with
  | zero => simp at hi hj; omega
  | succ m ih =>
    have h0 : i % q = j % q := by simpa [digit] using h 0 (Nat.zero_lt_succ m)
    have hdiv_lt_i : i / q < q ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hi
    have hdiv_lt_j : j / q < q ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact hj
    have hdiv_eq : i / q = j / q := by
      apply ih hdiv_lt_i hdiv_lt_j
      intro k hk
      have hk' := h (k + 1) (Nat.succ_lt_succ hk)
      unfold digit at hk' ⊢
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hk'
    rw [← Nat.mod_add_div i q, ← Nat.mod_add_div j q, h0, hdiv_eq]

-- ============================================================
-- Part 3: Core Correlation Vanishing for v = 0
-- ============================================================

private lemma zccsSeq_v0_eq {q m : ℕ} (α β : ZMod q) (π : ℕ → ℕ)
    (c : ℕ → ℕ → ZMod q) (c0 : ZMod q) (p n : Fin q) (i : ℕ) :
    zccsSeq α β π c c0 m 0 p.val n.val i =
      (α * (∑ k ∈ Finset.range (m - 1), digitZ q (π k) i * digitZ q (π (k + 1)) i) +
        uniSum c (digitVec q i) m + c0 +
        β * (p.val : ZMod q) * digitZ q (π (m - 1)) i) +
      (n.val : ZMod q) * digitZ q (π 0) i := by
  unfold zccsSeq zccsVal digitVec
  simp only [Nat.sub_zero, Finset.range_zero, Finset.sum_empty, add_zero]
  have hp : digit q 0 p.val = p.val := by
    unfold digit; simp [Nat.mod_eq_of_lt p.isLt]
  rw [hp]
  ring

private lemma corrSet_v0_pos_eq_zero {q m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (α β : ZMod q) (hα : IsUnit α) (hβ : IsUnit β)
    (π : ℕ → ℕ) (hπ : IsPermRange π m) (c : ℕ → ℕ → ZMod q) (c0 : ZMod q)
    (p₁ p₂ : Fin q) (t : ℕ) (ht_lt : t < q ^ m) (hne : p₁ ≠ p₂ ∨ t ≠ 0) :
    corrSet (fun n : Fin q => zccsSeq α β π c c0 m 0 p₁.val n.val)
            (fun n : Fin q => zccsSeq α β π c c0 m 0 p₂.val n.val)
            (q ^ m) (t : ℤ) = 0 := by
  have : NeZero q := ⟨by omega⟩
  have hq0 : 0 < q := by omega
  let base : Fin q → ℕ → ZMod q := fun p i =>
    α * (∑ k ∈ Finset.range (m - 1), digitZ q (π k) i * digitZ q (π (k + 1)) i) +
      uniSum c (digitVec q i) m + c0 +
      β * (p.val : ZMod q) * digitZ q (π (m - 1)) i
  -- Swap sum over n : Fin q inside sum over i ∈ range (q^m - t)
  unfold corrSet corr
  simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
  unfold corrPos
  rw [Finset.sum_comm]
  -- Eliminate all i where digit q (π 0) i ≠ digit q (π 0) (i + t)
  let S : Finset ℕ := (Finset.range (q ^ m - t)).filter
    (fun i => digit q (π 0) i = digit q (π 0) (i + t))
  have hterm_eq : ∀ i ∈ Finset.range (q ^ m - t),
      (∑ n : Fin q, (xi q) ^ (zccsSeq α β π c c0 m 0 p₁.val n.val i -
          zccsSeq α β π c c0 m 0 p₂.val n.val (i + t)).val) =
      if digit q (π 0) i = digit q (π 0) (i + t) then
        (q : ℂ) * eChar q (base p₁ i - base p₂ (i + t))
      else 0 := by
    intro i _
    have hsum_e : (∑ n : Fin q, (xi q) ^ (zccsSeq α β π c c0 m 0 p₁.val n.val i -
          zccsSeq α β π c c0 m 0 p₂.val n.val (i + t)).val) =
        eChar q (base p₁ i - base p₂ (i + t)) *
          ∑ n : Fin q, eChar q ((n.val : ZMod q) * (digitZ q (π 0) i - digitZ q (π 0) (i + t))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      rw [zccsSeq_v0_eq, zccsSeq_v0_eq]
      have hdiff :
          (base p₁ i + (n.val : ZMod q) * digitZ q (π 0) i) -
            (base p₂ (i + t) + (n.val : ZMod q) * digitZ q (π 0) (i + t)) =
          (base p₁ i - base p₂ (i + t)) +
            (n.val : ZMod q) * (digitZ q (π 0) i - digitZ q (π 0) (i + t)) := by ring
      change eChar q _ = _
      rw [hdiff, eChar_add hq0]
    rw [hsum_e]
    split_ifs with heq
    · have hsub0 : digitZ q (π 0) i - digitZ q (π 0) (i + t) = 0 := by
        unfold digitZ; rw [heq, sub_self]
      simp [hsub0, eChar_zero, mul_comm]
    · have hsub_ne : digitZ q (π 0) i - digitZ q (π 0) (i + t) ≠ 0 := by
        intro h0
        have heqZ : digitZ q (π 0) i = digitZ q (π 0) (i + t) := sub_eq_zero.mp h0
        have h1 : (digit q (π 0) i : ZMod q).val = digit q (π 0) i := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt_q hq0 _ _)]
        have h2 : (digit q (π 0) (i + t) : ZMod q).val = digit q (π 0) (i + t) := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt_q hq0 _ _)]
        exact heq (by rw [← h1, ← h2]; exact congrArg ZMod.val heqZ)
      rw [sum_eChar_mul_eq_zero hq _ hsub_ne, mul_zero]
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_filter, ← Finset.mul_sum]
  suffices hmain : ∑ i ∈ S, eChar q (base p₁ i - base p₂ (i + t)) = 0 by
    rw [hmain, mul_zero]
  -- Split into Case 1: t = 0 (so p₁ ≠ p₂) vs Case 2: 0 < t
  by_cases ht0 : t = 0
  · -- Case 1: t = 0, p₁ ≠ p₂
    subst ht0
    have hp_ne : p₁ ≠ p₂ := hne.resolve_right (by omega)
    have hS_eq : S = Finset.range (q ^ m) := by
      ext i; simp [S]
    rw [hS_eq]
    let a := π (m - 1)
    have ha_lt : a < m := hπ.1 (m - 1) (by omega)
    have hu_ne : β * ((p₁.val : ZMod q) - (p₂.val : ZMod q)) ≠ 0 := by
      intro h0
      have hdiff0 : (p₁.val : ZMod q) - (p₂.val : ZMod q) = 0 := by
        obtain ⟨u, rfl⟩ := hβ
        have := congrArg (fun z => ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * z) h0
        simpa [← mul_assoc] using this
      have heqZ : (p₁.val : ZMod q) = (p₂.val : ZMod q) := sub_eq_zero.mp hdiff0
      have hval : p₁.val = p₂.val := by
        have h1 : (p₁.val : ZMod q).val = p₁.val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt p₁.isLt]
        have h2 : (p₂.val : ZMod q).val = p₂.val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt p₂.isLt]
        rw [← h1, ← h2]; exact congrArg ZMod.val heqZ
      exact hp_ne (Fin.ext hval)
    let rep : ℕ → ℕ := fun i => setDigit q a i 0
    rw [← Finset.sum_fiberwise_of_maps_to (g := rep) (t := (Finset.range (q ^ m)).image rep)
        (fun i hi => Finset.mem_image_of_mem rep hi)]
    apply Finset.sum_eq_zero
    intro i₀ hi₀
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp hi₀
    have hj₀_lt : j₀ < q ^ m := Finset.mem_range.mp hj₀
    have hfib : (Finset.range (q ^ m)).filter (fun i => rep i = rep j₀) =
        (Finset.univ : Finset (Fin q)).image (fun r => setDigit q a j₀ r.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hi_lt, hrep⟩
        refine ⟨⟨digit q a i, digit_lt_q hq0 _ _⟩, ?_⟩
        have hi_eq : setDigit q a (rep i) (digit q a i) = i := by
          dsimp [rep]; rw [setDigit_setDigit hq hq0]
          unfold setDigit; have := digit_mul_pow_le q a i; omega
        calc setDigit q a j₀ (digit q a i)
            = setDigit q a (rep j₀) (digit q a i) := (setDigit_setDigit hq hq0).symm
          _ = setDigit q a (rep i) (digit q a i) := by rw [hrep]
          _ = i := hi_eq
      · rintro ⟨r, rfl⟩
        exact ⟨setDigit_lt hq ha_lt hj₀_lt r.isLt, setDigit_setDigit hq r.isLt⟩
    rw [hfib, Finset.sum_image]
    · have hrew : ∀ r : Fin q,
          eChar q (base p₁ (setDigit q a j₀ r.val) - base p₂ (setDigit q a j₀ r.val + 0)) =
          eChar q ((r.val : ZMod q) * (β * ((p₁.val : ZMod q) - (p₂.val : ZMod q)))) := by
        intro r
        have hdiff : base p₁ (setDigit q a j₀ r.val) - base p₂ (setDigit q a j₀ r.val + 0) =
            (r.val : ZMod q) * (β * ((p₁.val : ZMod q) - (p₂.val : ZMod q))) := by
          have hd : digitZ q (π (m - 1)) (setDigit q a j₀ r.val) = (r.val : ZMod q) := by
            unfold digitZ; exact congrArg Nat.cast (digit_setDigit_eq hq r.isLt)
          simp only [add_zero, base, hd]
          ring
        rw [hdiff]
      rw [Finset.sum_congr rfl (fun r _ => hrew r)]
      exact sum_eChar_mul_eq_zero hq _ hu_ne
    · intro r₁ _ r₂ _ hEq
      have := congrArg (digit q a) hEq
      rw [digit_setDigit_eq hq r₁.isLt, digit_setDigit_eq hq r₂.isLt] at this
      exact Fin.ext this
  · -- Case 2: 0 < t < q ^ m — Paterson / Davis–Jedwab digit-v₀ pairing!
    have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
    have hex_diff : ∀ i ∈ S, ∃ v, v < m ∧ digit q (π v) i ≠ digit q (π v) (i + t) := by
      intro i hi
      have hi_lt : i < q ^ m - t := (Finset.mem_filter.mp hi).1 |> Finset.mem_range.mp
      by_contra hall
      push Not at hall
      have heq_all : ∀ k < m, digit q k i = digit q k (i + t) := by
        intro k hk
        obtain ⟨v, hv, rfl⟩ := hπ.2.2 k hk
        exact hall v hv
      have := eq_of_digits_eq hq (by omega) (by omega) heq_all
      omega
    let vOf : ℕ → ℕ := fun i =>
      if h : ∃ v, v < m ∧ digit q (π v) i ≠ digit q (π v) (i + t) then Nat.find h else 0
    have hvOf_spec : ∀ i ∈ S,
        1 ≤ vOf i ∧ vOf i < m ∧
        digit q (π (vOf i)) i ≠ digit q (π (vOf i)) (i + t) ∧
        (∀ u < vOf i, digit q (π u) i = digit q (π u) (i + t)) := by
      intro i hi
      have hex := hex_diff i hi
      have hv_def : vOf i = Nat.find hex := dif_pos hex
      have hspec := Nat.find_spec hex
      have hmin : ∀ u < Nat.find hex, digit q (π u) i = digit q (π u) (i + t) := by
        intro u hu
        have hnot := Nat.find_min hex hu
        push Not at hnot
        exact hnot (lt_trans hu hspec.1)
      have hv_pos : 1 ≤ Nat.find hex := by
        by_contra h0
        have heq0 : Nat.find hex = 0 := by omega
        have hdig0 : digit q (π 0) i = digit q (π 0) (i + t) := (Finset.mem_filter.mp hi).2
        rw [heq0] at hspec
        exact hspec.2 hdig0
      rw [hv_def]
      exact ⟨hv_pos, hspec.1, hspec.2, hmin⟩
    let aOf : ℕ → ℕ := fun i => π (vOf i - 1)
    let rep : ℕ → ℕ := fun i => setDigit q (aOf i) i 0
    -- Key invariance of vOf, aOf, rep along the q-cycle r ↦ setDigit q (aOf i) i r
    have hcycle : ∀ i ∈ S, ∀ r < q,
        let i' := setDigit q (aOf i) i r
        i' ∈ S ∧ vOf i' = vOf i ∧ aOf i' = aOf i ∧ rep i' = rep i ∧
        i' + t = setDigit q (aOf i) (i + t) r := by
      intro i hi r hr
      dsimp only
      have hi_lt : i < q ^ m - t := (Finset.mem_filter.mp hi).1 |> Finset.mem_range.mp
      obtain ⟨hv1, hvm, hvne, hvmin⟩ := hvOf_spec i hi
      have ha_lt : aOf i < m := hπ.1 (vOf i - 1) (by omega)
      have hda_eq : digit q (aOf i) i = digit q (aOf i) (i + t) := hvmin (vOf i - 1) (by omega)
      have hadd : setDigit q (aOf i) i r + t = setDigit q (aOf i) (i + t) r :=
        (setDigit_add hda_eq).symm
      have hj'_lt : setDigit q (aOf i) (i + t) r < q ^ m :=
        setDigit_lt hq ha_lt (by omega) hr
      have hi'_lt : setDigit q (aOf i) i r < q ^ m - t := by omega
      have hdig_same : ∀ u < m,
          (digit q (π u) (setDigit q (aOf i) i r) = digit q (π u) (setDigit q (aOf i) i r + t)) ↔
          (digit q (π u) i = digit q (π u) (i + t)) := by
        intro u hu
        rw [hadd]
        by_cases hua : π u = aOf i
        · rw [hua, digit_setDigit_eq hq hr, digit_setDigit_eq hq hr]
          exact ⟨fun _ => hda_eq, fun _ => rfl⟩
        · rw [digit_setDigit_ne hq hr hua, digit_setDigit_ne hq hr hua]
      have hi'_S : setDigit q (aOf i) i r ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi'_lt, ?_⟩
        exact (hdig_same 0 (by omega)).mpr (Finset.mem_filter.mp hi).2
      have hv'_eq : vOf (setDigit q (aOf i) i r) = vOf i := by
        obtain ⟨_, hv'm, hv'ne, hv'min⟩ := hvOf_spec _ hi'_S
        by_contra hne_v
        rcases Nat.lt_or_gt_of_ne hne_v with hlt | hgt
        · exact hv'ne ((hdig_same _ hv'm).mpr (hvmin _ hlt))
        · exact hvne ((hdig_same _ hvm).mp (hv'min _ hgt))
      have ha'_eq : aOf (setDigit q (aOf i) i r) = aOf i := by
        dsimp [aOf]; rw [hv'_eq]
      have hrep'_eq : rep (setDigit q (aOf i) i r) = rep i := by
        dsimp [rep]; rw [ha'_eq]; exact setDigit_setDigit hq hr
      exact ⟨hi'_S, hv'_eq, ha'_eq, hrep'_eq, hadd⟩
    -- Partition S by rep and show each fiber sums to 0!
    rw [← Finset.sum_fiberwise_of_maps_to (g := rep) (t := S.image rep)
        (fun i hi => Finset.mem_image_of_mem rep hi)]
    apply Finset.sum_eq_zero
    intro i₀ hi₀
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.mp hi₀
    obtain ⟨hj0_S, _, _, _, _⟩ := hcycle j₀ hj₀ 0 hq0
    have hfib : S.filter (fun i => rep i = rep j₀) =
        (Finset.univ : Finset (Fin q)).image (fun r => setDigit q (aOf j₀) j₀ r.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hiS, hrep⟩
        have ha_eq_j0 : aOf i = aOf j₀ := by
          have h1 := (hcycle i hiS 0 hq0).2.2.1
          have h2 := (hcycle j₀ hj₀ 0 hq0).2.2.1
          dsimp [rep] at hrep
          rw [← h1, hrep, h2]
        refine ⟨⟨digit q (aOf j₀) i, digit_lt_q hq0 _ _⟩, ?_⟩
        have hi_eq : setDigit q (aOf i) (rep i) (digit q (aOf i) i) = i := by
          dsimp [rep]; rw [setDigit_setDigit hq hq0]
          unfold setDigit; have := digit_mul_pow_le q (aOf i) i; omega
        calc setDigit q (aOf j₀) j₀ (digit q (aOf j₀) i)
            = setDigit q (aOf j₀) (rep j₀) (digit q (aOf j₀) i) := (setDigit_setDigit hq hq0).symm
          _ = setDigit q (aOf i) (rep i) (digit q (aOf i) i) := by rw [ha_eq_j0, hrep]
          _ = i := hi_eq
      · rintro ⟨r, rfl⟩
        have hc := hcycle j₀ hj₀ r.val r.isLt
        exact ⟨hc.1, hc.2.2.2.1⟩
    rw [hfib, Finset.sum_image]
    · -- Compute base p₁ (setDigit q a j₀ r) - base p₂ (setDigit q a j₀ r + t)
      obtain ⟨hv1, hvm, hvne, hvmin⟩ := hvOf_spec j₀ hj₀
      let v0 := vOf j₀
      let a := aOf j₀
      have hda_eq : digit q a j₀ = digit q a (j₀ + t) := hvmin (v0 - 1) (by omega)
      let Δ : ZMod q := digitZ q (π v0) j₀ - digitZ q (π v0) (j₀ + t)
      have hΔ_ne : Δ ≠ 0 := by
        intro h0
        have heqZ : digitZ q (π v0) j₀ = digitZ q (π v0) (j₀ + t) := sub_eq_zero.mp h0
        have h1 : (digit q (π v0) j₀ : ZMod q).val = digit q (π v0) j₀ := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt_q hq0 _ _)]
        have h2 : (digit q (π v0) (j₀ + t) : ZMod q).val = digit q (π v0) (j₀ + t) := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (digit_lt_q hq0 _ _)]
        exact hvne (by rw [← h1, ← h2]; exact congrArg ZMod.val heqZ)
      have hαΔ_ne : α * Δ ≠ 0 := by
        intro h0
        obtain ⟨u, rfl⟩ := hα
        have := congrArg (fun z => ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * z) h0
        exact hΔ_ne (by simpa [← mul_assoc] using this)
      let j₀0 := setDigit q a j₀ 0
      have hdiff_r : ∀ r : Fin q,
          base p₁ (setDigit q a j₀ r.val) - base p₂ (setDigit q a j₀ r.val + t) =
          (base p₁ j₀0 - base p₂ (j₀0 + t)) + (r.val : ZMod q) * (α * Δ) := by
        intro r
        have hadd_r := (hcycle j₀ hj₀ r.val r.isLt).2.2.2.2
        have hadd_0 := (hcycle j₀ hj₀ 0 hq0).2.2.2.2
        rw [hadd_r, hadd_0]
        -- Helper: digitZ comparison for setDigit q a x r
        have hdz_eq : ∀ x : ℕ, ∀ s < q, digitZ q a (setDigit q a x s) = (s : ZMod q) :=
          fun x s hs => by unfold digitZ; rw [digit_setDigit_eq hq hs]
        have hdz_ne : ∀ x : ℕ, ∀ k ≠ a, ∀ s < q, digitZ q k (setDigit q a x s) = digitZ q k x :=
          fun x k hk s hs => by unfold digitZ; rw [digit_setDigit_ne hq hs hk]
        -- 1. uniSum difference is independent of r (k = a cancels, k ≠ a unchanged)
        have huni : uniSum c (digitVec q (setDigit q a j₀ r.val)) m -
              uniSum c (digitVec q (setDigit q a (j₀ + t) r.val)) m =
            uniSum c (digitVec q j₀0) m -
              uniSum c (digitVec q (setDigit q a (j₀ + t) 0)) m := by
          unfold uniSum digitVec
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro l _
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro k _
          by_cases hka : k = a
          · subst hka
            simp only [j₀0, hdz_eq _ r.val r.isLt, hdz_eq _ 0 hq0, sub_self]
          · simp only [j₀0, hdz_ne _ k hka r.val r.isLt, hdz_ne _ k hka 0 hq0]
        -- 2. tail term β * p * x_{π(m-1)} is independent of r since π(m-1) ≠ a
        have htail_ne : π (m - 1) ≠ a := by
          intro heq
          have := hπ.2.1 (m - 1) (v0 - 1) (by omega) (by omega) heq
          omega
        have htail1 : digitZ q (π (m - 1)) (setDigit q a j₀ r.val) = digitZ q (π (m - 1)) j₀0 := by
          simp only [j₀0, hdz_ne _ _ htail_ne r.val r.isLt, hdz_ne _ _ htail_ne 0 hq0]
        have htail2 : digitZ q (π (m - 1)) (setDigit q a (j₀ + t) r.val) =
            digitZ q (π (m - 1)) (setDigit q a (j₀ + t) 0) := by
          simp only [hdz_ne _ _ htail_ne r.val r.isLt, hdz_ne _ _ htail_ne 0 hq0]
        -- 3. crossSum difference shifts by (r : ZMod q) * Δ
        have hcross : (∑ k ∈ Finset.range (m - 1),
              (digitZ q (π k) (setDigit q a j₀ r.val) * digitZ q (π (k + 1)) (setDigit q a j₀ r.val) -
               digitZ q (π k) (setDigit q a (j₀ + t) r.val) * digitZ q (π (k + 1)) (setDigit q a (j₀ + t) r.val))) =
            (∑ k ∈ Finset.range (m - 1),
              (digitZ q (π k) j₀0 * digitZ q (π (k + 1)) j₀0 -
               digitZ q (π k) (setDigit q a (j₀ + t) 0) * digitZ q (π (k + 1)) (setDigit q a (j₀ + t) 0))) +
            (r.val : ZMod q) * Δ := by
          have hmem : v0 - 1 ∈ Finset.range (m - 1) := Finset.mem_range.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
          have hrest : ∑ k ∈ (Finset.range (m - 1)).erase (v0 - 1),
                (digitZ q (π k) (setDigit q a j₀ r.val) * digitZ q (π (k + 1)) (setDigit q a j₀ r.val) -
                 digitZ q (π k) (setDigit q a (j₀ + t) r.val) * digitZ q (π (k + 1)) (setDigit q a (j₀ + t) r.val)) =
              ∑ k ∈ (Finset.range (m - 1)).erase (v0 - 1),
                (digitZ q (π k) j₀0 * digitZ q (π (k + 1)) j₀0 -
                 digitZ q (π k) (setDigit q a (j₀ + t) 0) * digitZ q (π (k + 1)) (setDigit q a (j₀ + t) 0)) := by
            apply Finset.sum_congr rfl; intro k hk
            have hk_ne : k ≠ v0 - 1 := (Finset.mem_erase.mp hk).1
            have hk_lt : k < m - 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
            have hπk_ne : π k ≠ a := by
              intro heq; exact hk_ne (hπ.2.1 k (v0 - 1) (by omega) (by omega) heq)
            by_cases hk1 : k + 1 = v0 - 1
            · -- k + 1 = v0 - 1: x_{π k}(j₀) = x_{π k}(j₀ + t), so both sides are 0!
              have hπk1_eq : π (k + 1) = a := by rw [hk1]
              have hdigk : digitZ q (π k) j₀ = digitZ q (π k) (j₀ + t) := by
                unfold digitZ; rw [hvmin k (by omega)]
              simp only [j₀0, hπk1_eq, hdz_ne _ _ hπk_ne r.val r.isLt, hdz_ne _ _ hπk_ne 0 hq0,
                hdz_eq _ r.val r.isLt, hdz_eq _ 0 hq0, hdigk, sub_self]
            · have hπk1_ne : π (k + 1) ≠ a := by
                intro heq; exact hk1 (hπ.2.1 (k + 1) (v0 - 1) (by omega) (by omega) heq)
              simp only [j₀0, hdz_ne _ _ hπk_ne r.val r.isLt, hdz_ne _ _ hπk_ne 0 hq0,
                hdz_ne _ _ hπk1_ne r.val r.isLt, hdz_ne _ _ hπk1_ne 0 hq0]
          rw [hrest]
          have hidx : v0 - 1 + 1 = v0 := by omega
          have hπv0_ne : π v0 ≠ a := by
            intro heq
            have := hπ.2.1 v0 (v0 - 1) (by omega) (by omega) heq
            omega
          have hπa : π (v0 - 1) = a := rfl
          simp only [j₀0, hidx, hπa, hdz_eq _ r.val r.isLt, hdz_eq _ 0 hq0,
            hdz_ne _ _ hπv0_ne r.val r.isLt, hdz_ne _ _ hπv0_ne 0 hq0,
            Nat.cast_zero, zero_mul, sub_self, zero_add, Δ]
          ring
        -- Assemble all three parts!
        dsimp only [base]
        rw [htail1, htail2]
        have hcross' :
            (∑ k ∈ Finset.range (m - 1), digitZ q (π k) (setDigit q a j₀ r.val) *
              digitZ q (π (k + 1)) (setDigit q a j₀ r.val)) -
            (∑ k ∈ Finset.range (m - 1), digitZ q (π k) (setDigit q a (j₀ + t) r.val) *
              digitZ q (π (k + 1)) (setDigit q a (j₀ + t) r.val)) =
            ((∑ k ∈ Finset.range (m - 1), digitZ q (π k) j₀0 * digitZ q (π (k + 1)) j₀0) -
             (∑ k ∈ Finset.range (m - 1), digitZ q (π k) (setDigit q a (j₀ + t) 0) *
              digitZ q (π (k + 1)) (setDigit q a (j₀ + t) 0))) + (r.val : ZMod q) * Δ := by
          simpa only [Finset.sum_sub_distrib] using hcross
        linear_combination α * hcross' + huni
      have hsum_f : (∑ r : Fin q, eChar q (base p₁ (setDigit q a j₀ r.val) -
            base p₂ (setDigit q a j₀ r.val + t))) =
          eChar q (base p₁ j₀0 - base p₂ (j₀0 + t)) *
            ∑ r : Fin q, eChar q ((r.val : ZMod q) * (α * Δ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        rw [hdiff_r r, eChar_add hq0]
      rw [hsum_f, sum_eChar_mul_eq_zero hq _ hαΔ_ne, mul_zero]
    · intro r₁ _ r₂ _ hEq
      have := congrArg (digit q (aOf j₀)) hEq
      rw [digit_setDigit_eq hq r₁.isLt, digit_setDigit_eq hq r₂.isLt] at this
      exact Fin.ext this

-- ============================================================
-- Part 4: Final Proof of Audit.A2582.claim_12
-- ============================================================

private lemma corrSet_neg_eq_star {q N : ℕ} (hq : 0 < q)
    (A B : Fin N → ℕ → ZMod q) (L : ℕ) (τ : ℤ) (hτ : τ < 0) :
    corrSet A B L τ = star (corrSet B A L (-τ)) := by
  unfold corrSet corr
  have hnot : ¬ (0 ≤ τ) := not_le.mpr hτ
  have hpos : 0 ≤ -τ := by omega
  simp only [hnot, hpos, ↓reduceIte, corrPos, star_sum]
  apply Finset.sum_congr rfl; intro n _
  apply Finset.sum_congr rfl; intro i _
  rw [aux_star_xi_pow_val hq, neg_sub]

theorem solution : Audit.A2582.claim_12 := by
  intro q m hq hm α β hα hβ π hπ c c0
  have hq0 : 0 < q := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- Zero-shift autocorrelation = q * q^m
    intro p
    unfold corrSet corr corrPos
    simp only [le_refl, ↓reduceIte, Int.toNat_zero, Nat.sub_zero, add_zero, sub_self,
      ZMod.val_zero, pow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
  · -- Nonzero-shift autocorrelation = 0
    intro p τ hτ hlt
    by_cases hnonneg : 0 ≤ τ
    · have hcast : τ = (τ.natAbs : ℤ) := (Int.natAbs_of_nonneg hnonneg).symm
      rw [hcast]
      exact corrSet_v0_pos_eq_zero hq hm α β hα hβ π hπ c c0 p p τ.natAbs hlt
        (Or.inr (Int.natAbs_ne_zero.mpr hτ))
    · have hneg : τ < 0 := not_le.mp hnonneg
      rw [corrSet_neg_eq_star hq0 _ _ _ τ hneg]
      have hcast : -τ = (τ.natAbs : ℤ) := by omega
      rw [hcast, corrSet_v0_pos_eq_zero hq hm α β hα hβ π hπ c c0 p p τ.natAbs hlt
          (Or.inr (Int.natAbs_ne_zero.mpr hτ)), star_zero]
  · -- Cross-correlation for p₁ ≠ p₂ = 0
    intro p₁ p₂ hpne τ hlt
    by_cases hnonneg : 0 ≤ τ
    · have hcast : τ = (τ.natAbs : ℤ) := (Int.natAbs_of_nonneg hnonneg).symm
      rw [hcast]
      exact corrSet_v0_pos_eq_zero hq hm α β hα hβ π hπ c c0 p₁ p₂ τ.natAbs hlt (Or.inl hpne)
    · have hneg : τ < 0 := not_le.mp hnonneg
      rw [corrSet_neg_eq_star hq0 _ _ _ τ hneg]
      have hcast : -τ = (τ.natAbs : ℤ) := by omega
      rw [hcast, corrSet_v0_pos_eq_zero hq hm α β hα hβ π hπ c c0 p₂ p₁ τ.natAbs hlt
          (Or.inl hpne.symm), star_zero]

end Sub.S6544
