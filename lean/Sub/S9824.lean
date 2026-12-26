import Mathlib
import Audit.A3351

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9824

open Audit.A3351


/-- ==================== proof of claim_5 (Lemma le-css) ==================== -/

noncomputable def p5_ω (z : ZMod 3) : ℂ := (xi 3) ^ z.val

lemma p5_ω_add (z₁ z₂ : ZMod 3) : p5_ω (z₁ + z₂) = p5_ω z₁ * p5_ω z₂ := by
  unfold p5_ω
  have hpow : (xi 3) ^ 3 = 1 := aux_xi_pow (by norm_num)
  have hval : (z₁ + z₂).val = (z₁.val + z₂.val) % 3 := ZMod.val_add z₁ z₂
  rw [hval]
  have hper : ∀ n : ℕ, (xi 3) ^ (n % 3) = (xi 3) ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n 3]
    rw [pow_add, pow_mul, hpow, one_pow, one_mul]
  rw [hper, pow_add]

lemma p5_ω_cube (z : ZMod 3) : (p5_ω z) ^ 3 = 1 := by
  unfold p5_ω
  rw [← pow_mul]
  rw [show z.val * 3 = 3 * z.val by ring, pow_mul]
  rw [aux_xi_pow (by norm_num : (3 : ℕ) ≠ 0), one_pow]

lemma p5_ω_ne_one {z : ZMod 3} (hz : z ≠ 0) : p5_ω z ≠ 1 := by
  unfold p5_ω
  have hzval : z.val = 1 ∨ z.val = 2 := by
    have hlt : z.val < 3 := ZMod.val_lt z
    have hne : z.val ≠ 0 := by
      intro h0
      apply hz
      rw [← ZMod.natCast_zmod_val z, h0]
      norm_num
    omega
  rcases hzval with h1 | h2
  · rw [h1]
    simpa using aux_xi3_ne_one
  · rw [h2]
    intro h
    have h1 : xi 3 = 1 := by
      have hpow : (xi 3) ^ 3 = 1 := aux_xi_pow (by norm_num : (3 : ℕ) ≠ 0)
      rw [show 3 = 1 + 2 by norm_num, pow_add, h] at hpow
      simpa using hpow
    exact aux_xi3_ne_one h1

lemma p5_ω_geom {z : ZMod 3} (hz : z ≠ 0) : (∑ e ∈ Finset.range 3, (p5_ω z) ^ e) = 0 := by
  have h := geom_sum_mul (p5_ω z) 3
  rw [p5_ω_cube, sub_self] at h
  rcases mul_eq_zero.mp h with h1 | h1
  · exact h1
  · exact False.elim (p5_ω_ne_one hz (eq_of_sub_eq_zero h1))

lemma p5_sum_n (F Δx0 : ZMod 3) :
    (∑ n : Fin 3, p5_ω (F + (n.val : ZMod 3) * Δx0)) =
      if Δx0 = 0 then 3 * p5_ω F else 0 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, zero_mul,
    Nat.cast_one, one_mul, Nat.cast_ofNat]
  have h1 : p5_ω (F + Δx0) = p5_ω F * p5_ω Δx0 := p5_ω_add F Δx0
  have h2 : p5_ω (F + (2 : ZMod 3) * Δx0) = p5_ω F * (p5_ω Δx0) ^ 2 := by
    have h : (2 : ZMod 3) * Δx0 = Δx0 + Δx0 := by ring
    rw [h, p5_ω_add, p5_ω_add, pow_two]
  rw [h1, h2]
  simp only [add_zero]
  by_cases hz : Δx0 = 0
  · subst hz
    simp [p5_ω]
    ring
  · rw [if_neg hz]
    have hg : (1 : ℂ) + p5_ω Δx0 + (p5_ω Δx0) ^ 2 = 0 := by
      simpa [Finset.sum_range_succ] using (p5_ω_geom hz)
    calc p5_ω F + p5_ω F * p5_ω Δx0 + p5_ω F * (p5_ω Δx0) ^ 2
        = p5_ω F * (1 + p5_ω Δx0 + (p5_ω Δx0) ^ 2) := by ring
      _ = 0 := by rw [hg, mul_zero]



def d3 (k i : ℕ) : ℕ := (i / 3^k) % 3
def rep (p s i : ℕ) : ℕ := i % 3^p + s * 3^p + (i / 3^(p+1)) * 3^(p+1)

lemma low_lt (p s i : ℕ) (hs : s < 3) : i % 3^p + s * 3^p < 3^(p+1) := by
  have hp : 0 < 3^p := pow_pos (by norm_num) p
  rw [show 3^(p+1) = 3 * 3^p by rw [pow_succ']]
  have hmod : i % 3^p < 3^p := Nat.mod_lt _ hp
  have hs' : s * 3^p < 3 * 3^p := Nat.mul_lt_mul_of_pos_right hs hp
  nlinarith

lemma rep_mod_low (p s i : ℕ) : rep p s i % 3^p = i % 3^p := by
  unfold rep
  rw [show (i / 3^(p+1)) * 3^(p+1) = (i / 3^(p+1) * 3) * 3^p by
    rw [pow_succ']; ring]
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_mod]

lemma rep_div_high (p s i : ℕ) (hs : s < 3) : rep p s i / 3^(p+1) = i / 3^(p+1) := by
  unfold rep
  have h3p1 : 0 < 3^(p+1) := pow_pos (by norm_num) (p+1)
  rw [show (i / 3^(p+1)) * 3^(p+1) = 3^(p+1) * (i / 3^(p+1)) by ring]
  rw [Nat.add_mul_div_left _ _ h3p1, Nat.div_eq_of_lt (low_lt p s i hs), zero_add]

lemma rep_digit_p (p s i : ℕ) (hs : s < 3) : d3 p (rep p s i) = s := by
  unfold d3
  have hp : 0 < 3^p := pow_pos (by norm_num) p
  have hrew : rep p s i = i % 3^p + 3^p * (s + (i / 3^(p+1)) * 3) := by
    unfold rep
    rw [pow_succ']
    ring
  rw [hrew, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), zero_add]
  rw [show s + (i / 3^(p+1)) * 3 = s + 3 * (i / 3^(p+1)) by ring]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

lemma digit_of_mod_eq {k p x y : ℕ} (hkp : k + 1 ≤ p) (hxy : x % 3^p = y % 3^p) :
    d3 k x = d3 k y := by
  unfold d3
  have hk : 0 < 3^k := pow_pos (by norm_num) k
  have hpowsplit : 3^p = 3^k * 3^(p-k) := by
    rw [← pow_add]
    congr 1
    omega
  have h3div : 3 ∣ 3^(p-k) := by
    have hpk : 1 ≤ p - k := by omega
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hpk
    rw [hj, show 1 + j = j + 1 by omega, pow_succ']
    exact ⟨3^j, by ring⟩
  have hlemma : ∀ z : ℕ, (z / 3^k) % 3 = ((z % 3^p) / 3^k) % 3 := by
    intro z
    have hz : z = 3^k * ((z / 3^p) * 3^(p-k)) + z % 3^p := by
      calc z = 3^p * (z / 3^p) + z % 3^p := (Nat.div_add_mod z (3^p)).symm
        _ = 3^k * ((z / 3^p) * 3^(p-k)) + z % 3^p := by
          nth_rewrite 1 [hpowsplit]
          ring
    conv_lhs => rw [hz]
    rw [Nat.mul_add_div hk]
    rw [Nat.add_mod]
    have hcmod : ((z / 3^p) * 3^(p-k)) % 3 = 0 := by
      obtain ⟨c', hc'⟩ := h3div
      rw [hc']
      rw [show (z / 3^p) * (3 * c') = 3 * ((z / 3^p) * c') by ring, Nat.mul_mod_right]
    rw [hcmod, zero_add, Nat.mod_mod]
  rw [hlemma x, hlemma y, hxy]

lemma rep_digit_low {p s i k : ℕ} (hkp : k < p) : d3 k (rep p s i) = d3 k i := by
  apply digit_of_mod_eq (p := p) (by omega)
  rw [rep_mod_low]

lemma digit_of_div_eq {k p x y : ℕ} (hkp : p + 1 ≤ k)
    (hxy : x / 3^(p+1) = y / 3^(p+1)) : d3 k x = d3 k y := by
  unfold d3
  have hpowsplit : 3^k = 3^(p+1) * 3^(k - (p+1)) := by
    rw [← pow_add, Nat.add_sub_of_le hkp]
  rw [hpowsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hxy]

lemma rep_digit_high {p s i k : ℕ} (hs : s < 3) (hpk : p < k) :
    d3 k (rep p s i) = d3 k i := by
  apply digit_of_div_eq (k := k) (p := p) (by omega)
  rw [rep_div_high p s i hs]

lemma rep_lt {p s i m : ℕ} (hs : s < 3) (hpm : p < m) (hi : i < 3^m) :
    rep p s i < 3^m := by
  unfold rep
  have h3p1 : 0 < 3^(p+1) := pow_pos (by norm_num) (p+1)
  have hq : i / 3^(p+1) < 3^(m - (p+1)) := by
    rw [Nat.div_lt_iff_lt_mul h3p1]
    rw [show 3^(m - (p+1)) * 3^(p+1) = 3^m by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    exact hi
  have hpow : 3^(m - (p+1)) * 3^(p+1) = 3^m := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  calc i % 3^p + s * 3^p + (i / 3^(p+1)) * 3^(p+1)
      < 3^(p+1) + (i / 3^(p+1)) * 3^(p+1) := Nat.add_lt_add_right (low_lt p s i hs) _
    _ = (i / 3^(p+1) + 1) * 3^(p+1) := by ring
    _ ≤ 3^(m - (p+1)) * 3^(p+1) := Nat.mul_le_mul_right _ (by omega)
    _ = 3^m := hpow

lemma digit_eq_of_lt {m k i : ℕ} (hi : i < 3^m) (hk : m ≤ k) : d3 k i = 0 := by
  unfold d3
  have hlt : i < 3^k := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) hk)
  rw [Nat.div_eq_of_lt hlt]

lemma rep_digit {p s i k m : ℕ} (hp : p < m) (hs : s < 3) (hk : k < m) :
    d3 k (rep p s i) = if k = p then s else d3 k i := by
  by_cases h : k = p
  · subst k
    simp [rep_digit_p p s i hs]
  · simp [h]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact rep_digit_low hlt
    · exact rep_digit_high hs hgt

lemma decomp (p i : ℕ) :
    i = (i / 3^(p+1)) * 3^(p+1) + d3 p i * 3^p + i % 3^p := by
  have hdiv : i / 3^p = 3 * (i / 3^(p+1)) + d3 p i := by
    unfold d3
    have h := Nat.div_add_mod (i / 3^p) 3
    rw [show (i / 3^p) / 3 = i / 3^(p+1) by
      rw [Nat.div_div_eq_div_mul, pow_succ]] at h
    exact h.symm
  calc i = 3^p * (i / 3^p) + i % 3^p := (Nat.div_add_mod i (3^p)).symm
    _ = 3^p * (3 * (i / 3^(p+1)) + d3 p i) + i % 3^p := by rw [hdiv]
    _ = (i / 3^(p+1)) * 3^(p+1) + d3 p i * 3^p + i % 3^p := by
      rw [pow_succ]
      ring

lemma rep_eq_sub_add (p s i : ℕ) :
    rep p s i = i - d3 p i * 3^p + s * 3^p := by
  have hcore : rep p s i + d3 p i * 3^p = i + s * 3^p := by
    calc rep p s i + d3 p i * 3^p
        = (i % 3^p + s * 3^p + (i / 3^(p+1)) * 3^(p+1)) + d3 p i * 3^p := rfl
      _ = ((i / 3^(p+1)) * 3^(p+1) + d3 p i * 3^p + i % 3^p) + s * 3^p := by ring
      _ = i + s * 3^p := by rw [← decomp p i]
  have hle : d3 p i * 3^p ≤ i := by
    conv_rhs => rw [decomp p i]
    omega
  omega

lemma rep_add (p s i t : ℕ) (hd : d3 p i = d3 p (i + t)) :
    rep p s (i + t) = rep p s i + t := by
  rw [rep_eq_sub_add p s (i + t), rep_eq_sub_add p s i, ← hd]
  have hle : d3 p i * 3^p ≤ i := by
    conv_rhs => rw [decomp p i]
    omega
  have hle2 : d3 p i * 3^p ≤ i + t := by omega
  omega


lemma d3_eq_digit (k i : ℕ) : d3 k i = digit 3 k i := rfl

lemma digit_sum (m i : ℕ) (hi : i < 3^m) :
    (∑ k ∈ Finset.range m, d3 k i * 3^k) = i := by
  induction m generalizing i with
  | zero => simp at hi ⊢; omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsum : (∑ k ∈ Finset.range m, d3 k i * 3^k) = i % 3^m := by
      calc (∑ k ∈ Finset.range m, d3 k i * 3^k)
          = (∑ k ∈ Finset.range m, d3 k (i % 3^m) * 3^k) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mem_range] at hk
            have : d3 k i = d3 k (i % 3^m) := by
              symm
              apply digit_of_mod_eq (p := m) (by omega)
              rw [Nat.mod_mod]
            rw [this]
        _ = i % 3^m := ih (i % 3^m) (Nat.mod_lt _ (pow_pos (by norm_num) m))
    rw [hsum]
    have hi' : i < 3 * 3^m := by simpa [pow_succ'] using hi
    have hq : i / 3^m < 3 := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) m)]
      simpa [mul_comm] using hi'
    unfold d3
    rw [Nat.mod_eq_of_lt hq]
    rw [mul_comm (i / 3^m) (3^m), Nat.mod_add_div]

lemma exists_diff_digit (m i t : ℕ) (hi : i < 3^m) (hit : i + t < 3^m) (ht : 0 < t) :
    ∃ k < m, d3 k i ≠ d3 k (i + t) := by
  by_contra h
  push_neg at h
  have hsum := digit_sum m i hi
  have hsum' := digit_sum m (i + t) hit
  have heq : (∑ k ∈ Finset.range m, d3 k i * 3^k) =
      (∑ k ∈ Finset.range m, d3 k (i + t) * 3^k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [h k hk]
  rw [hsum, hsum'] at heq
  omega

lemma exists_diff_perm (m i t : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m)
    (hi : i < 3^m) (hit : i + t < 3^m) (ht : 0 < t) :
    ∃ v, v < m ∧ d3 (π v) i ≠ d3 (π v) (i + t) := by
  obtain ⟨k, hk, hdiff⟩ := exists_diff_digit m i t hi hit ht
  obtain ⟨v, hv, hpiv⟩ := hπ.2.2 k hk
  refine ⟨v, hv, ?_⟩
  rw [hpiv]
  exact hdiff

/-- smallest v with π v a differing digit between i and i+t. -/
noncomputable def firstDiff (m i t : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m)
    (hi : i < 3^m) (hit : i + t < 3^m) (ht : 0 < t) : ℕ :=
  Nat.find (exists_diff_perm m i t π hπ hi hit ht)

lemma firstDiff_spec (m i t : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m)
    (hi : i < 3^m) (hit : i + t < 3^m) (ht : 0 < t) :
    firstDiff m i t π hπ hi hit ht < m ∧
    d3 (π (firstDiff m i t π hπ hi hit ht)) i ≠
      d3 (π (firstDiff m i t π hπ hi hit ht)) (i + t) := by
  unfold firstDiff
  exact Nat.find_spec (exists_diff_perm m i t π hπ hi hit ht)

lemma firstDiff_min (m i t : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m)
    (hi : i < 3^m) (hit : i + t < 3^m) (ht : 0 < t)
    {v : ℕ} (hv : v < firstDiff m i t π hπ hi hit ht) :
    d3 (π v) i = d3 (π v) (i + t) := by
  by_contra hne
  have hfd := firstDiff_spec m i t π hπ hi hit ht
  have hlt : firstDiff m i t π hπ hi hit ht ≤ v :=
    Nat.find_min' (exists_diff_perm m i t π hπ hi hit ht)
      ⟨lt_of_lt_of_le hv (le_of_lt hfd.1), hne⟩
  omega

lemma firstDiff_pos (m i t : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m)
    (hi : i < 3^m) (hit : i + t < 3^m) (ht : 0 < t)
    (hd0 : d3 (π 0) i = d3 (π 0) (i + t)) :
    1 ≤ firstDiff m i t π hπ hi hit ht := by
  have hfd := firstDiff_spec m i t π hπ hi hit ht
  by_contra h
  have hz : firstDiff m i t π hπ hi hit ht = 0 := by omega
  rw [hz] at hfd
  exact hfd.2 hd0


lemma digitZ_rep {p s i k m : ℕ} (hp : p < m) (hs : s < 3) (hk : k < m) :
    digitZ 3 k (rep p s i) = (if k = p then (s : ZMod 3) else (d3 k i : ZMod 3)) := by
  unfold digitZ
  change (d3 k (rep p s i) : ZMod 3) = if k = p then (s : ZMod 3) else (d3 k i : ZMod 3)
  rw [rep_digit hp hs hk]
  split_ifs <;> rfl

lemma quad_rep_change (m p s i : ℕ) (c : ℕ → ZMod 3) (hp : p < m) (hs : s < 3) :
    (∑ k ∈ Finset.range m, c k * (digitZ 3 k (rep p s i)) ^ 2)
      - (∑ k ∈ Finset.range m, c k * (digitZ 3 k (rep p 0 i)) ^ 2)
      = c p * (s : ZMod 3) ^ 2 := by
  have hp_mem : p ∈ Finset.range m := Finset.mem_range.mpr hp
  rw [← Finset.sum_erase_add _ _ hp_mem, ← Finset.sum_erase_add _ _ hp_mem]
  have herase : (∑ k ∈ (Finset.range m).erase p, c k * (digitZ 3 k (rep p s i)) ^ 2)
      = (∑ k ∈ (Finset.range m).erase p, c k * (digitZ 3 k (rep p 0 i)) ^ 2) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_erase] at hk
    have hk' : k < m := Finset.mem_range.mp hk.2
    rw [digitZ_rep hp hs hk', digitZ_rep hp (by norm_num) hk']
    simp [hk.1]
  rw [herase]
  rw [digitZ_rep hp hs hp, digitZ_rep hp (by norm_num) hp]
  simp

lemma lin_rep_change (m p s i : ℕ) (d : ℕ → ZMod 3) (hp : p < m) (hs : s < 3) :
    (∑ k ∈ Finset.range m, d k * digitZ 3 k (rep p s i))
      - (∑ k ∈ Finset.range m, d k * digitZ 3 k (rep p 0 i))
      = d p * (s : ZMod 3) := by
  have hp_mem : p ∈ Finset.range m := Finset.mem_range.mpr hp
  rw [← Finset.sum_erase_add _ _ hp_mem, ← Finset.sum_erase_add _ _ hp_mem]
  have herase : (∑ k ∈ (Finset.range m).erase p, d k * digitZ 3 k (rep p s i))
      = (∑ k ∈ (Finset.range m).erase p, d k * digitZ 3 k (rep p 0 i)) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_erase] at hk
    have hk' : k < m := Finset.mem_range.mp hk.2
    rw [digitZ_rep hp hs hk', digitZ_rep hp (by norm_num) hk']
    simp [hk.1]
  rw [herase]
  rw [digitZ_rep hp hs hp, digitZ_rep hp (by norm_num) hp]
  simp

lemma delta_pi {m p v : ℕ} {π : ℕ → ℕ}
    (hπinj : ∀ a b, a < m → b < m → π a = π b → a = b)
    (hv : v < m) (hpv : π (v - 1) = p) (hs : ZMod 3) :
    ∀ k, k < m → (if π k = p then hs else 0) = if k = v - 1 then hs else 0 := by
  intro k hk
  by_cases h : π k = p
  · have hkv : k = v - 1 := by
      apply hπinj k (v - 1) hk (by omega)
      rw [h, hpv]
    rw [if_pos h, if_pos hkv]
  · have hkv : k ≠ v - 1 := by
      intro hk'
      apply h
      rw [hk', hpv]
    rw [if_neg h, if_neg hkv]

lemma crossSum_rep_change (m p s v i : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m)
    (hpm : p < m) (hs : s < 3) (hv1 : 1 ≤ v) (hvm : v < m) (hpv : p = π (v - 1)) :
    crossSum π (digitVec 3 (rep p s i)) m - crossSum π (digitVec 3 (rep p 0 i)) m =
      (if 2 ≤ v then digitZ 3 (π (v - 2)) (rep p 0 i) * (s : ZMod 3) else 0)
        + (s : ZMod 3) * digitZ 3 (π v) (rep p 0 i) := by
  have hterm : ∀ k ∈ Finset.range (m - 1),
      digitZ 3 (π k) (rep p s i) * digitZ 3 (π (k + 1)) (rep p s i)
        - digitZ 3 (π k) (rep p 0 i) * digitZ 3 (π (k + 1)) (rep p 0 i)
      = (if k = v - 2 then digitZ 3 (π k) (rep p 0 i) * (s : ZMod 3) else 0)
        + (if k = v - 1 then (s : ZMod 3) * digitZ 3 (π (k + 1)) (rep p 0 i) else 0) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk1 : k < m := by omega
    have hk2 : k + 1 < m := by omega
    have hπk : π k < m := hπ.1 k hk1
    have hπk1 : π (k + 1) < m := hπ.1 (k + 1) hk2
    have h1 := digitZ_rep (i := i) hpm hs hπk
    have h2 := digitZ_rep (i := i) hpm hs hπk1
    have h10 := digitZ_rep (p := p) (s := 0) (i := i) (k := π k) (m := m) hpm (by norm_num) hπk
    have h20 := digitZ_rep (p := p) (s := 0) (i := i) (k := π (k+1)) (m := m) hpm (by norm_num) hπk1
    have hkv_of : ∀ j (hj : j < m), π j = p → j = v - 1 := by
      intro j hj h
      apply hπ.2.1 j (v - 1) hj (by omega)
      rw [h, hpv.symm]
    have hpk_iff : (π k = p) ↔ k = v - 1 := by
      constructor
      · exact hkv_of k hk1
      · intro h; rw [h, hpv.symm]
    have hpk1_iff : (π (k + 1) = p) ↔ (2 ≤ v ∧ k = v - 2) := by
      constructor
      · intro h
        have hk1v : k + 1 = v - 1 := hkv_of (k + 1) hk2 h
        exact ⟨by omega, by omega⟩
      · rintro ⟨_, hkv2⟩
        have : k + 1 = v - 1 := by omega
        rw [this, hpv.symm]
    simp only [h1, h2, h10, h20, hpk_iff, hpk1_iff]
    split_ifs <;> (first | omega | (norm_num <;> ring))
  unfold crossSum
  simp only [digitVec]
  rw [← Finset.sum_sub_distrib]
  calc ∑ k ∈ Finset.range (m - 1),
        (digitZ 3 (π k) (rep p s i) * digitZ 3 (π (k + 1)) (rep p s i)
          - digitZ 3 (π k) (rep p 0 i) * digitZ 3 (π (k + 1)) (rep p 0 i))
      = ∑ k ∈ Finset.range (m - 1),
          ((if k = v - 2 then digitZ 3 (π k) (rep p 0 i) * (s : ZMod 3) else 0)
            + (if k = v - 1 then (s : ZMod 3) * digitZ 3 (π (k + 1)) (rep p 0 i) else 0)) :=
          Finset.sum_congr rfl hterm
    _ = (∑ k ∈ Finset.range (m - 1), if k = v - 2 then digitZ 3 (π k) (rep p 0 i) * (s : ZMod 3) else 0)
        + (∑ k ∈ Finset.range (m - 1), if k = v - 1 then (s : ZMod 3) * digitZ 3 (π (k + 1)) (rep p 0 i) else 0) :=
          Finset.sum_add_distrib
    _ = (if 2 ≤ v then digitZ 3 (π (v - 2)) (rep p 0 i) * (s : ZMod 3) else 0)
        + (s : ZMod 3) * digitZ 3 (π v) (rep p 0 i) := by
      have hv1mem : v - 1 ∈ Finset.range (m - 1) := by
        simp only [Finset.mem_range]
        omega
      rw [Finset.sum_ite_eq' (Finset.range (m - 1)) (v - 2),
          Finset.sum_ite_eq' (Finset.range (m - 1)) (v - 1)]
      have hv11 : v - 1 + 1 = v := by omega
      by_cases h2v : 2 ≤ v
      · have hv2mem : v - 2 ∈ Finset.range (m - 1) := by
          simp only [Finset.mem_range]
          omega
        simp [h2v, hv2mem, hv1mem, hv11]
      · have hv1eq : v = 1 := by omega
        have h0mem : v - 2 ∈ Finset.range (m - 1) := by
          simp only [Finset.mem_range]
          omega
        have hπ0 : π (v - 2) = p := by
          simpa [hv1eq] using hpv.symm
        have hdv2 : digitZ 3 (π (v - 2)) (rep p 0 i) = 0 := by
          rw [digitZ_rep (p := p) (s := 0) (i := i) (k := π (v - 2)) (m := m) hpm (by norm_num)
            (hπ.1 (v - 2) (by omega))]
          simp [hπ0]
        simp [h2v, h0mem, hv1mem, hv11, hdv2]


/-- ==================== main proof of claim_5 ==================== -/

def p5_A (m : ℕ) (α : ZMod 3) (π : ℕ → ℕ) (c d : ℕ → ZMod 3) (d0 : ZMod 3)
    (n : Fin 3) (i : ℕ) : ZMod 3 :=
  ternVal α π c d d0 m (digitVec 3 i) + (n.val : ZMod 3) * digitZ 3 (π 0) i

def p5_Dx0 (m : ℕ) (π : ℕ → ℕ) (i t : ℕ) : ZMod 3 :=
  digitZ 3 (π 0) i - digitZ 3 (π 0) (i + t)

def p5_F (m : ℕ) (α : ZMod 3) (π : ℕ → ℕ) (c d : ℕ → ZMod 3) (d0 : ZMod 3)
    (i t : ℕ) : ZMod 3 :=
  ternVal α π c d d0 m (digitVec 3 i) - ternVal α π c d d0 m (digitVec 3 (i + t))

lemma p5_corrSet_neg (A : Fin 3 → ℕ → ZMod 3) (L t : ℕ) :
    corrSet A A L (-(t : ℤ)) = star (corrSet A A L (t : ℤ)) := by
  unfold corrSet
  calc (∑ n : Fin 3, corr (A n) (A n) L (-(t : ℤ)))
      = ∑ n : Fin 3, star (corr (A n) (A n) L (t : ℤ)) := by
          apply Finset.sum_congr rfl
          intro n _
          exact prove_claim_1 3 (by norm_num) L (A n) (A n) (t : ℤ)
    _ = star (∑ n : Fin 3, corr (A n) (A n) L (t : ℤ)) := by
          rw [star_sum]

lemma p5_corrSet_pos_reduce (m t : ℕ) (α : ZMod 3) (π : ℕ → ℕ)
    (c d : ℕ → ZMod 3) (d0 : ZMod 3) (ht : 0 < t) (htL : t < 3 ^ m) :
    corrSet (p5_A m α π c d d0) (p5_A m α π c d d0) (3 ^ m) (t : ℤ) =
      3 * ∑ i ∈ (Finset.range (3 ^ m - t)).filter (fun i => p5_Dx0 m π i t = 0),
        p5_ω (p5_F m α π c d d0 i t) := by
  unfold corrSet
  have hcorr : ∀ n : Fin 3,
      corr (p5_A m α π c d d0 n) (p5_A m α π c d d0 n) (3 ^ m) (t : ℤ) =
        corrPos (p5_A m α π c d d0 n) (p5_A m α π c d d0 n) (3 ^ m) t := by
    intro n
    unfold corr
    rw [if_pos (by exact_mod_cast (Nat.zero_le t) : (0 : ℤ) ≤ (t : ℤ))]
    simp
  simp_rw [hcorr]
  unfold corrPos
  rw [← Finset.sum_comm]
  have hswap : (∑ i ∈ Finset.range (3 ^ m - t), ∑ n : Fin 3,
      (xi 3) ^ ((p5_A m α π c d d0 n i - p5_A m α π c d d0 n (i + t)).val)) =
      ∑ i ∈ Finset.range (3 ^ m - t),
        (if p5_Dx0 m π i t = 0 then 3 * p5_ω (p5_F m α π c d d0 i t) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hdiff : ∀ n : Fin 3,
        p5_A m α π c d d0 n i - p5_A m α π c d d0 n (i + t) =
          p5_F m α π c d d0 i t + (n.val : ZMod 3) * p5_Dx0 m π i t := by
      intro n
      unfold p5_A p5_F p5_Dx0
      ring
    simp_rw [hdiff]
    change (∑ n : Fin 3, p5_ω (p5_F m α π c d d0 i t +
        (n.val : ZMod 3) * p5_Dx0 m π i t)) = _
    rw [p5_sum_n]
  rw [hswap]
  rw [← Finset.sum_filter]
  rw [Finset.mul_sum]


/-- ==================== orbit decomposition for claim_5 ==================== -/

def p5_S (m t : ℕ) (π : ℕ → ℕ) : Finset ℕ :=
  (Finset.range (3 ^ m - t)).filter (fun i => p5_Dx0 m π i t = 0)

lemma p5_mem_S_lt {m t i : ℕ} {π : ℕ → ℕ} (hi : i ∈ p5_S m t π) : i < 3 ^ m - t := by
  exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1

lemma p5_mem_S_Dx0 {m t i : ℕ} {π : ℕ → ℕ} (hi : i ∈ p5_S m t π) :
    p5_Dx0 m π i t = 0 := (Finset.mem_filter.mp hi).2

lemma p5_mem_S_iL {m t i : ℕ} {π : ℕ → ℕ} (htL : t < 3 ^ m)
    (hi : i ∈ p5_S m t π) : i < 3 ^ m := by
  have h := p5_mem_S_lt hi
  omega

lemma p5_mem_S_itL {m t i : ℕ} {π : ℕ → ℕ} (htL : t < 3 ^ m)
    (hi : i ∈ p5_S m t π) : i + t < 3 ^ m := by
  have h := p5_mem_S_lt hi
  omega

lemma p5_Dx0_eq_zero_iff (m : ℕ) (π : ℕ → ℕ) (i t : ℕ) :
    p5_Dx0 m π i t = 0 ↔ d3 (π 0) i = d3 (π 0) (i + t) := by
  unfold p5_Dx0 digitZ digit
  rw [sub_eq_zero]
  change ((d3 (π 0) i : ℕ) : ZMod 3) = ((d3 (π 0) (i + t) : ℕ) : ZMod 3) ↔
    d3 (π 0) i = d3 (π 0) (i + t)
  rw [ZMod.natCast_eq_natCast_iff']
  have h1 : d3 (π 0) i < 3 := Nat.mod_lt _ (by norm_num)
  have h2 : d3 (π 0) (i + t) < 3 := Nat.mod_lt _ (by norm_num)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

lemma p5_rep_digit_ne {p s k x : ℕ} (hs : s < 3) (hkp : k ≠ p) :
    d3 k (rep p s x) = d3 k x := by
  have hp : p < max p k + 1 := by omega
  have hk : k < max p k + 1 := by omega
  rw [rep_digit hp hs hk, if_neg hkp]

lemma p5_p_eq {m t i v p : ℕ} {π : ℕ → ℕ} (hvm : v < m) (hv1 : 1 ≤ v)
    (hpv : p = π (v - 1))
    (hEq : ∀ u < v, d3 (π u) i = d3 (π u) (i + t)) :
    d3 p i = d3 p (i + t) := by
  rw [hpv]
  exact hEq (v - 1) (by omega)

lemma p5_rep_shift {m p s i t : ℕ} (hpm : p < m) (hs : s < 3)
    (hd : d3 p i = d3 p (i + t)) :
    rep p s i + t = rep p s (i + t) := by
  exact (rep_add p s i t hd).symm

lemma p5_i0_shift {m p i t : ℕ} (hpm : p < m)
    (hd : d3 p i = d3 p (i + t)) :
    rep p 0 i + t = rep p 0 (i + t) := p5_rep_shift hpm (by norm_num) hd

lemma p5_orbit_lt {m t i s p : ℕ} (htL : t < 3 ^ m)
    (hpm : p < m) (hs : s < 3) (hiL : i < 3 ^ m - t)
    (hd : d3 p i = d3 p (i + t)) :
    rep p s (rep p 0 i) < 3 ^ m - t := by
  have hitL' : i + t < 3 ^ m := by omega
  have hi0shift : rep p 0 i + t = rep p 0 (i + t) := p5_i0_shift hpm hd
  have hd0 : d3 p (rep p 0 i) = d3 p (rep p 0 i + t) := by
    rw [hi0shift]
    rw [rep_digit_p p 0 i (by norm_num), rep_digit_p p 0 (i + t) (by norm_num)]
  have htot : rep p s (rep p 0 i) + t = rep p s (rep p 0 (i + t)) := by
    rw [p5_rep_shift hpm hs hd0, hi0shift]
  have hi0tL : rep p 0 (i + t) < 3 ^ m := rep_lt (by norm_num) hpm hitL'
  have hL : rep p s (rep p 0 (i + t)) < 3 ^ m := rep_lt hs hpm hi0tL
  omega

lemma p5_orbit_Dx0 {m t i s p : ℕ} {π : ℕ → ℕ}
    (hpm : p < m) (hs : s < 3)
    (hd : d3 p i = d3 p (i + t)) (hDx0 : p5_Dx0 m π i t = 0) :
    p5_Dx0 m π (rep p s (rep p 0 i)) t = 0 := by
  rw [p5_Dx0_eq_zero_iff]
  have hi0shift : rep p 0 i + t = rep p 0 (i + t) := p5_i0_shift hpm hd
  have hd0 : d3 p (rep p 0 i) = d3 p (rep p 0 i + t) := by
    rw [hi0shift]
    rw [rep_digit_p p 0 i (by norm_num), rep_digit_p p 0 (i + t) (by norm_num)]
  have htot : rep p s (rep p 0 i) + t = rep p s (rep p 0 (i + t)) := by
    rw [p5_rep_shift hpm hs hd0, hi0shift]
  rw [htot]
  by_cases hπ0 : π 0 = p
  · rw [hπ0]
    rw [rep_digit_p p s (rep p 0 i) hs, rep_digit_p p s (rep p 0 (i + t)) hs]
  · rw [p5_rep_digit_ne hs hπ0, p5_rep_digit_ne (by norm_num : (0:ℕ) < 3) hπ0,
        p5_rep_digit_ne hs hπ0, p5_rep_digit_ne (by norm_num : (0:ℕ) < 3) hπ0]
    exact (p5_Dx0_eq_zero_iff m π i t).mp hDx0

lemma p5_ternVal_rep_change (m p s v i : ℕ) (α : ZMod 3) (π : ℕ → ℕ)
    (hπ : IsPermRange π m) (c d : ℕ → ZMod 3) (d0 : ZMod 3)
    (hpm : p < m) (hs : s < 3) (hv1 : 1 ≤ v) (hvm : v < m) (hpv : p = π (v - 1)) :
    ternVal α π c d d0 m (digitVec 3 (rep p s i))
      - ternVal α π c d d0 m (digitVec 3 (rep p 0 i)) =
    α * ((if 2 ≤ v then digitZ 3 (π (v - 2)) (rep p 0 i) * (s : ZMod 3) else 0)
          + (s : ZMod 3) * digitZ 3 (π v) (rep p 0 i))
      + c p * (s : ZMod 3) ^ 2 + d p * (s : ZMod 3) := by
  unfold ternVal
  have hq : (∑ k ∈ Finset.range m, c k * (digitVec 3 (rep p s i) k) ^ 2)
      - (∑ k ∈ Finset.range m, c k * (digitVec 3 (rep p 0 i) k) ^ 2)
      = c p * (s : ZMod 3) ^ 2 := by
    simpa [digitVec] using (quad_rep_change m p s i c hpm hs)
  have hl : (∑ k ∈ Finset.range m, d k * digitVec 3 (rep p s i) k)
      - (∑ k ∈ Finset.range m, d k * digitVec 3 (rep p 0 i) k)
      = d p * (s : ZMod 3) := by
    simpa [digitVec] using (lin_rep_change m p s i d hpm hs)
  have hc := crossSum_rep_change m p s v i π hπ hpm hs hv1 hvm hpv
  calc
    (α * crossSum π (digitVec 3 (rep p s i)) m
      + (∑ k ∈ Finset.range m, c k * (digitVec 3 (rep p s i) k) ^ 2)
      + (∑ k ∈ Finset.range m, d k * digitVec 3 (rep p s i) k) + d0)
      - (α * crossSum π (digitVec 3 (rep p 0 i)) m
      + (∑ k ∈ Finset.range m, c k * (digitVec 3 (rep p 0 i) k) ^ 2)
      + (∑ k ∈ Finset.range m, d k * digitVec 3 (rep p 0 i) k) + d0)
      = α * (crossSum π (digitVec 3 (rep p s i)) m
              - crossSum π (digitVec 3 (rep p 0 i)) m)
        + ((∑ k ∈ Finset.range m, c k * (digitVec 3 (rep p s i) k) ^ 2)
            - (∑ k ∈ Finset.range m, c k * (digitVec 3 (rep p 0 i) k) ^ 2))
        + ((∑ k ∈ Finset.range m, d k * digitVec 3 (rep p s i) k)
            - (∑ k ∈ Finset.range m, d k * digitVec 3 (rep p 0 i) k)) := by ring
    _ = α * ((if 2 ≤ v then digitZ 3 (π (v - 2)) (rep p 0 i) * (s : ZMod 3) else 0)
          + (s : ZMod 3) * digitZ 3 (π v) (rep p 0 i))
      + c p * (s : ZMod 3) ^ 2 + d p * (s : ZMod 3) := by
        rw [hc, hq, hl]

lemma rep_idem0 (p i : ℕ) : rep p 0 (rep p 0 i) = rep p 0 i := by
  rw [rep_eq_sub_add p 0 (rep p 0 i), rep_digit_p p 0 i (by norm_num)]
  simp

lemma rep_of_digit_zero (p x : ℕ) (hx : d3 p x = 0) : rep p 0 x = x := by
  rw [rep_eq_sub_add p 0 x, hx]
  simp

lemma p5_F_linear (m t i₀ j₀ p v s : ℕ) (α : ZMod 3) (π : ℕ → ℕ)
    (hπ : IsPermRange π m) (c d : ℕ → ZMod 3) (d0 : ZMod 3)
    (hpm : p < m) (hs : s < 3) (hv1 : 1 ≤ v) (hvm : v < m) (hpv : p = π (v - 1))
    (hi0 : d3 p i₀ = 0) (hj0 : d3 p j₀ = 0) (hshift : i₀ + t = j₀)
    (hEq : ∀ u < v, d3 (π u) i₀ = d3 (π u) j₀) :
    p5_F m α π c d d0 (rep p s i₀) t =
      p5_F m α π c d d0 i₀ t
        + (s : ZMod 3) * (α * (digitZ 3 (π v) i₀ - digitZ 3 (π v) (i₀ + t))) := by
  have hTi := p5_ternVal_rep_change m p s v i₀ α π hπ c d d0 hpm hs hv1 hvm hpv
  have hTj := p5_ternVal_rep_change m p s v j₀ α π hπ c d d0 hpm hs hv1 hvm hpv
  rw [rep_of_digit_zero p i₀ hi0] at hTi
  rw [rep_of_digit_zero p j₀ hj0] at hTj
  have hd0 : d3 p i₀ = d3 p (i₀ + t) := by
    rw [hshift, hi0, hj0]
  have hjs : rep p s j₀ = rep p s i₀ + t := by
    rw [← hshift]
    exact rep_add p s i₀ t hd0
  have hA : (if 2 ≤ v then digitZ 3 (π (v - 2)) i₀ * (s : ZMod 3) else 0) =
      (if 2 ≤ v then digitZ 3 (π (v - 2)) j₀ * (s : ZMod 3) else 0) := by
    by_cases h2v : 2 ≤ v
    · rw [if_pos h2v, if_pos h2v]
      have heq := hEq (v - 2) (by omega)
      change (d3 (π (v - 2)) i₀ : ZMod 3) * (s : ZMod 3) =
        (d3 (π (v - 2)) j₀ : ZMod 3) * (s : ZMod 3)
      rw [heq]
    · simp [h2v]
  unfold p5_F
  rw [← hjs]
  calc
    (ternVal α π c d d0 m (digitVec 3 (rep p s i₀))
      - ternVal α π c d d0 m (digitVec 3 (rep p s j₀)))
      = (ternVal α π c d d0 m (digitVec 3 (rep p s i₀))
          - ternVal α π c d d0 m (digitVec 3 i₀))
        - (ternVal α π c d d0 m (digitVec 3 (rep p s j₀))
          - ternVal α π c d d0 m (digitVec 3 j₀))
        + (ternVal α π c d d0 m (digitVec 3 i₀)
          - ternVal α π c d d0 m (digitVec 3 j₀)) := by ring
    _ = (α * ((if 2 ≤ v then digitZ 3 (π (v - 2)) i₀ * (s : ZMod 3) else 0)
          + (s : ZMod 3) * digitZ 3 (π v) i₀) + c p * (s : ZMod 3) ^ 2 + d p * (s : ZMod 3))
        - (α * ((if 2 ≤ v then digitZ 3 (π (v - 2)) j₀ * (s : ZMod 3) else 0)
          + (s : ZMod 3) * digitZ 3 (π v) j₀) + c p * (s : ZMod 3) ^ 2 + d p * (s : ZMod 3))
        + (ternVal α π c d d0 m (digitVec 3 i₀)
          - ternVal α π c d d0 m (digitVec 3 j₀)) := by rw [hTi, hTj]
    _ = (ternVal α π c d d0 m (digitVec 3 i₀)
          - ternVal α π c d d0 m (digitVec 3 (i₀ + t)))
        + (s : ZMod 3) * (α * (digitZ 3 (π v) i₀ - digitZ 3 (π v) (i₀ + t))) := by
          rw [hA, ← hshift]
          ring

lemma p5_D_ne_zero (m : ℕ) (α : ZMod 3) (hα : IsUnit α) (π : ℕ → ℕ)
    (i₀ j₀ v : ℕ) (hNe : d3 (π v) i₀ ≠ d3 (π v) j₀) :
    α * (digitZ 3 (π v) i₀ - digitZ 3 (π v) j₀) ≠ 0 := by
  apply mul_ne_zero hα.ne_zero
  unfold digitZ digit
  rw [sub_ne_zero]
  intro h
  have hEqZ : (d3 (π v) i₀ : ZMod 3) = (d3 (π v) j₀ : ZMod 3) := h
  rw [ZMod.natCast_eq_natCast_iff'] at hEqZ
  have h1 : d3 (π v) i₀ < 3 := Nat.mod_lt _ (by norm_num)
  have h2 : d3 (π v) j₀ < 3 := Nat.mod_lt _ (by norm_num)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hEqZ
  exact hNe hEqZ

lemma p5_ω_nat_mul (s : ℕ) (D : ZMod 3) : p5_ω ((s : ZMod 3) * D) = (p5_ω D) ^ s := by
  induction s with
  | zero => simp [p5_ω]
  | succ s ih =>
    rw [Nat.cast_succ, add_mul, one_mul, p5_ω_add, ih, pow_succ]

lemma p5_orbit_Eq {m t i s p v : ℕ} {π : ℕ → ℕ} (hπ : IsPermRange π m)
    (hvm : v < m) (hv1 : 1 ≤ v) (hpm : p < m) (hpv : p = π (v - 1)) (hs : s < 3)
    (hEq : ∀ u < v, d3 (π u) i = d3 (π u) (i + t)) :
    ∀ u < v, d3 (π u) (rep p s (rep p 0 i)) =
      d3 (π u) (rep p s (rep p 0 i) + t) := by
  have hd : d3 p i = d3 p (i + t) := p5_p_eq hvm hv1 hpv hEq
  have hi0shift : rep p 0 i + t = rep p 0 (i + t) := p5_i0_shift hpm hd
  have hd0 : d3 p (rep p 0 i) = d3 p (rep p 0 i + t) := by
    rw [hi0shift]
    rw [rep_digit_p p 0 i (by norm_num), rep_digit_p p 0 (i + t) (by norm_num)]
  have htot : rep p s (rep p 0 i) + t = rep p s (rep p 0 (i + t)) := by
    rw [p5_rep_shift hpm hs hd0, hi0shift]
  intro u hu
  rw [htot]
  by_cases hpu : π u = p
  · have huv : u = v - 1 := by
      apply hπ.2.1 u (v - 1) (by omega) (by omega)
      rw [hpu, ← hpv]
    rw [hpu, rep_digit_p p s (rep p 0 i) hs,
      rep_digit_p p s (rep p 0 (i + t)) hs]
  · rw [p5_rep_digit_ne hs hpu, p5_rep_digit_ne (by norm_num : (0:ℕ) < 3) hpu,
        p5_rep_digit_ne hs hpu, p5_rep_digit_ne (by norm_num : (0:ℕ) < 3) hpu]
    exact hEq u hu

lemma p5_orbit_ne {m t i s p v : ℕ} {π : ℕ → ℕ} (hπ : IsPermRange π m)
    (hvm : v < m) (hv1 : 1 ≤ v) (hpm : p < m) (hpv : p = π (v - 1)) (hs : s < 3)
    (hd : d3 p i = d3 p (i + t))
    (hNe : d3 (π v) i ≠ d3 (π v) (i + t)) :
    d3 (π v) (rep p s (rep p 0 i)) ≠ d3 (π v) (rep p s (rep p 0 i) + t) := by
  have hi0shift : rep p 0 i + t = rep p 0 (i + t) := p5_i0_shift hpm hd
  have hd0 : d3 p (rep p 0 i) = d3 p (rep p 0 i + t) := by
    rw [hi0shift]
    rw [rep_digit_p p 0 i (by norm_num), rep_digit_p p 0 (i + t) (by norm_num)]
  have htot : rep p s (rep p 0 i) + t = rep p s (rep p 0 (i + t)) := by
    rw [p5_rep_shift hpm hs hd0, hi0shift]
  rw [htot]
  have hπvp : π v ≠ p := by
    intro h
    have hvv : v = v - 1 := hπ.2.1 v (v - 1) (by omega) (by omega) (by rw [h, ← hpv])
    omega
  rw [p5_rep_digit_ne hs hπvp, p5_rep_digit_ne (by norm_num : (0:ℕ) < 3) hπvp,
      p5_rep_digit_ne hs hπvp, p5_rep_digit_ne (by norm_num : (0:ℕ) < 3) hπvp]
  exact hNe

lemma rep_restore (p x : ℕ) : rep p (d3 p x) (rep p 0 x) = x := by
  rw [rep_eq_sub_add p (d3 p x) (rep p 0 x), rep_digit_p p 0 x (by norm_num)]
  rw [rep_eq_sub_add p 0 x]
  have hle : d3 p x * 3 ^ p ≤ x := by
    conv_rhs => rw [decomp p x]
    omega
  omega

noncomputable def p5_v (m t : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m) (ht : 0 < t)
    (i : ℕ) : ℕ :=
  if h : i < 3 ^ m ∧ i + t < 3 ^ m then
    firstDiff m i t π hπ h.1 h.2 ht
  else 0

noncomputable def p5_p (m t : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m) (ht : 0 < t)
    (i : ℕ) : ℕ := π (p5_v m t π hπ ht i - 1)

noncomputable def p5_sigma (m t : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m) (ht : 0 < t)
    (i : ℕ) : ℕ := rep (p5_p m t π hπ ht i) 0 i

lemma p5_v_eq (m t i : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m) (ht : 0 < t)
    (hiL : i < 3 ^ m) (hitL : i + t < 3 ^ m) :
    p5_v m t π hπ ht i = firstDiff m i t π hπ hiL hitL ht := by
  unfold p5_v
  rw [dif_pos ⟨hiL, hitL⟩]

lemma p5_p_eq_val (m t i : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m) (ht : 0 < t)
    (hiL : i < 3 ^ m) (hitL : i + t < 3 ^ m) :
    p5_p m t π hπ ht i = π (firstDiff m i t π hπ hiL hitL ht - 1) := by
  unfold p5_p
  rw [p5_v_eq m t i π hπ ht hiL hitL]

lemma p5_v_orbit (m t i s : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m)
    (ht : 0 < t) (htL : t < 3 ^ m) (hi : i ∈ p5_S m t π) (hs : s < 3) :
    p5_v m t π hπ ht
        (rep (p5_p m t π hπ ht i) s (rep (p5_p m t π hπ ht i) 0 i))
      = p5_v m t π hπ ht i := by
  let hiL := p5_mem_S_iL htL hi
  let hitL := p5_mem_S_itL htL hi
  let v := firstDiff m i t π hπ hiL hitL ht
  let p := π (v - 1)
  have hfd := firstDiff_spec m i t π hπ hiL hitL ht
  have hvpos : 1 ≤ v := firstDiff_pos m i t π hπ hiL hitL ht
    ((p5_Dx0_eq_zero_iff m π i t).mp (p5_mem_S_Dx0 hi))
  have hpm : p < m := hπ.1 (v - 1) (by omega)
  have hpv : p = π (v - 1) := rfl
  have hEq : ∀ u < v, d3 (π u) i = d3 (π u) (i + t) :=
    fun u hu => firstDiff_min m i t π hπ hiL hitL ht hu
  have hNe : d3 (π v) i ≠ d3 (π v) (i + t) := hfd.2
  have hd : d3 p i = d3 p (i + t) := p5_p_eq hfd.1 hvpos hpv hEq
  let i_s := rep p s (rep p 0 i)
  have hi_s_lt : i_s < 3 ^ m - t := p5_orbit_lt htL hpm hs (p5_mem_S_lt hi) hd
  have hi_s_L : i_s < 3 ^ m := by omega
  have hit_s_L : i_s + t < 3 ^ m := by omega
  have hEq_s := p5_orbit_Eq hπ hfd.1 hvpos hpm hpv hs hEq
  have hNe_s := p5_orbit_ne hπ hfd.1 hvpos hpm hpv hs hd hNe
  have hv_s_eq : firstDiff m i_s t π hπ hi_s_L hit_s_L ht = v := by
    apply le_antisymm
    · unfold firstDiff
      exact Nat.find_min' (exists_diff_perm m i_s t π hπ hi_s_L hit_s_L ht) ⟨hfd.1, hNe_s⟩
    · by_contra hnot
      have hlt : firstDiff m i_s t π hπ hi_s_L hit_s_L ht < v := by omega
      exact (firstDiff_spec m i_s t π hπ hi_s_L hit_s_L ht).2 (hEq_s _ hlt)
  rw [p5_p_eq_val m t i π hπ ht hiL hitL]
  rw [p5_v_eq m t i π hπ ht hiL hitL]
  change p5_v m t π hπ ht i_s = v
  rw [p5_v_eq m t i_s π hπ ht hi_s_L hit_s_L]
  exact hv_s_eq

lemma p5_p_orbit (m t i s : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m)
    (ht : 0 < t) (htL : t < 3 ^ m) (hi : i ∈ p5_S m t π) (hs : s < 3) :
    p5_p m t π hπ ht (rep (p5_p m t π hπ ht i) s (rep (p5_p m t π hπ ht i) 0 i))
      = p5_p m t π hπ ht i := by
  exact congrArg (fun z => π (z - 1)) (p5_v_orbit m t i s π hπ ht htL hi hs)


/-- ==================== final assembly for claim_5 ==================== -/

noncomputable def p5_R (m t : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m) (ht : 0 < t) : Finset ℕ :=
  (p5_S m t π).filter (fun i => d3 (p5_p m t π hπ ht i) i = 0)

lemma p5_sigma_d3 (m t i : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m) (ht : 0 < t) :
    d3 (p5_p m t π hπ ht i) (p5_sigma m t π hπ ht i) = 0 := by
  unfold p5_sigma
  exact rep_digit_p (p5_p m t π hπ ht i) 0 i (by norm_num)

lemma p5_sigma_mem_S (m t i : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m)
    (ht : 0 < t) (htL : t < 3 ^ m) (hi : i ∈ p5_S m t π) :
    p5_sigma m t π hπ ht i ∈ p5_S m t π := by
  let hiL := p5_mem_S_iL htL hi
  let hitL := p5_mem_S_itL htL hi
  let v := firstDiff m i t π hπ hiL hitL ht
  let p := π (v - 1)
  have hfd := firstDiff_spec m i t π hπ hiL hitL ht
  have hvpos : 1 ≤ v := firstDiff_pos m i t π hπ hiL hitL ht
    ((p5_Dx0_eq_zero_iff m π i t).mp (p5_mem_S_Dx0 hi))
  have hpm : p < m := hπ.1 (v - 1) (by omega)
  have hpv : p = π (v - 1) := rfl
  have hEq : ∀ u < v, d3 (π u) i = d3 (π u) (i + t) :=
    fun u hu => firstDiff_min m i t π hπ hiL hitL ht hu
  have hd : d3 p i = d3 p (i + t) := p5_p_eq hfd.1 hvpos hpv hEq
  have hpval : p5_p m t π hπ ht i = p := p5_p_eq_val m t i π hπ ht hiL hitL
  unfold p5_sigma
  rw [hpval]
  apply Finset.mem_filter.mpr
  constructor
  · simpa [rep_idem0 p i] using
      (p5_orbit_lt htL hpm (by norm_num : (0:ℕ) < 3) (p5_mem_S_lt hi) hd)
  · simpa [rep_idem0 p i] using
      (p5_orbit_Dx0 hpm (by norm_num : (0:ℕ) < 3) hd (p5_mem_S_Dx0 hi))

lemma p5_p_sigma (m t i : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m)
    (ht : 0 < t) (htL : t < 3 ^ m) (hi : i ∈ p5_S m t π) :
    p5_p m t π hπ ht (p5_sigma m t π hπ ht i) = p5_p m t π hπ ht i := by
  unfold p5_sigma
  simpa [rep_idem0] using (p5_p_orbit m t i 0 π hπ ht htL hi (by norm_num : (0:ℕ) < 3))

lemma p5_sigma_mem_R (m t i : ℕ) (π : ℕ → ℕ) (hπ : IsPermRange π m)
    (ht : 0 < t) (htL : t < 3 ^ m) (hi : i ∈ p5_S m t π) :
    p5_sigma m t π hπ ht i ∈ p5_R m t π hπ ht := by
  rw [p5_R]
  apply Finset.mem_filter.mpr
  constructor
  · exact p5_sigma_mem_S m t i π hπ ht htL hi
  · rw [p5_p_sigma m t i π hπ ht htL hi]
    exact p5_sigma_d3 m t i π hπ ht

lemma p5_single_orbit_sum (m t : ℕ) (α : ZMod 3) (hα : IsUnit α) (π : ℕ → ℕ)
    (hπ : IsPermRange π m) (c d : ℕ → ZMod 3) (d0 : ZMod 3)
    (ht : 0 < t) (htL : t < 3 ^ m) (i₀ : ℕ) (hi₀ : i₀ ∈ p5_R m t π hπ ht) :
    (∑ s : Fin 3, p5_ω (p5_F m α π c d d0
      (rep (p5_p m t π hπ ht i₀) s.val i₀) t)) = 0 := by
  have hi₀S : i₀ ∈ p5_S m t π := (Finset.mem_filter.mp hi₀).1
  have hi₀d3 : d3 (p5_p m t π hπ ht i₀) i₀ = 0 := (Finset.mem_filter.mp hi₀).2
  let hiL := p5_mem_S_iL htL hi₀S
  let hitL := p5_mem_S_itL htL hi₀S
  let v := firstDiff m i₀ t π hπ hiL hitL ht
  let p := p5_p m t π hπ ht i₀
  have hpval : p = π (v - 1) := by
    dsimp [p]
    exact p5_p_eq_val m t i₀ π hπ ht hiL hitL
  have hfd := firstDiff_spec m i₀ t π hπ hiL hitL ht
  have hvpos : 1 ≤ v := firstDiff_pos m i₀ t π hπ hiL hitL ht
    ((p5_Dx0_eq_zero_iff m π i₀ t).mp (p5_mem_S_Dx0 hi₀S))
  have hpm : p < m := by rw [hpval]; exact hπ.1 (v - 1) (by omega)
  have hEq : ∀ u < v, d3 (π u) i₀ = d3 (π u) (i₀ + t) :=
    fun u hu => firstDiff_min m i₀ t π hπ hiL hitL ht hu
  have hNe : d3 (π v) i₀ ≠ d3 (π v) (i₀ + t) := hfd.2
  have hj₀d3 : d3 p (i₀ + t) = 0 := by
    have hd : d3 p i₀ = d3 p (i₀ + t) := p5_p_eq hfd.1 hvpos hpval hEq
    rw [← hd]
    exact hi₀d3
  have hTerm : ∀ s : Fin 3,
      p5_F m α π c d d0 (rep p s.val i₀) t =
        p5_F m α π c d d0 i₀ t
          + (s.val : ZMod 3) * (α * (digitZ 3 (π v) i₀ - digitZ 3 (π v) (i₀ + t))) := by
    intro s
    exact p5_F_linear m t i₀ (i₀ + t) p v s.val α π hπ c d d0
      hpm s.isLt hvpos hfd.1 hpval hi₀d3 hj₀d3 rfl hEq
  let D : ZMod 3 := α * (digitZ 3 (π v) i₀ - digitZ 3 (π v) (i₀ + t))
  have hD : D ≠ 0 := p5_D_ne_zero m α hα π i₀ (i₀ + t) v hNe
  have hω : ∀ s : Fin 3,
      p5_ω (p5_F m α π c d d0 (rep p s.val i₀) t) =
        p5_ω (p5_F m α π c d d0 i₀ t) * (p5_ω D) ^ s.val := by
    intro s
    rw [hTerm s, p5_ω_add, p5_ω_nat_mul]
  change (∑ s : Fin 3, p5_ω (p5_F m α π c d d0 (rep p s.val i₀) t)) = 0
  calc
    (∑ s : Fin 3, p5_ω (p5_F m α π c d d0 (rep p s.val i₀) t))
      = ∑ s : Fin 3, p5_ω (p5_F m α π c d d0 i₀ t) * (p5_ω D) ^ s.val :=
          Finset.sum_congr rfl (fun s _ => hω s)
    _ = p5_ω (p5_F m α π c d d0 i₀ t) * (∑ s : Fin 3, (p5_ω D) ^ s.val) := by
          rw [Finset.mul_sum]
    _ = p5_ω (p5_F m α π c d d0 i₀ t) * (∑ e ∈ Finset.range 3, (p5_ω D) ^ e) := by
          congr 1
    _ = 0 := by rw [p5_ω_geom hD, mul_zero]

lemma rep_head_zero (p s x : ℕ) (hs : s < 3) : rep p 0 (rep p s x) = rep p 0 x := by
  rw [rep_eq_sub_add p 0 (rep p s x), rep_digit_p p s x hs]
  rw [rep_eq_sub_add p s x, rep_eq_sub_add p 0 x]
  have hle : d3 p x * 3 ^ p ≤ x := by
    conv_rhs => rw [decomp p x]
    omega
  omega

lemma p5_sum_S_zero (m t : ℕ) (α : ZMod 3) (hα : IsUnit α) (π : ℕ → ℕ)
    (hπ : IsPermRange π m) (c d : ℕ → ZMod 3) (d0 : ZMod 3)
    (ht : 0 < t) (htL : t < 3 ^ m) :
    ∑ i ∈ p5_S m t π, p5_ω (p5_F m α π c d d0 i t) = 0 := by
  let R := p5_R m t π hπ ht
  let toFun : ∀ a : ℕ, a ∈ p5_S m t π → ℕ × Fin 3 := fun a _ =>
    (p5_sigma m t π hπ ht a, ⟨d3 (p5_p m t π hπ ht a) a, Nat.mod_lt _ (by norm_num)⟩)
  let invFun : ℕ × Fin 3 → ℕ := fun b => rep (p5_p m t π hπ ht b.1) b.2.val b.1
  have hi : ∀ a (ha : a ∈ p5_S m t π), toFun a ha ∈ R ×ˢ (Finset.univ : Finset (Fin 3)) := by
    intro a ha
    apply Finset.mem_product.mpr
    constructor
    · exact p5_sigma_mem_R m t a π hπ ht htL ha
    · simp
  have hj : ∀ b (hb : b ∈ R ×ˢ (Finset.univ : Finset (Fin 3))),
      invFun b ∈ p5_S m t π := by
    intro b hb
    have hbR : b.1 ∈ R := (Finset.mem_product.mp hb).1
    have hbS : b.1 ∈ p5_S m t π := (Finset.mem_filter.mp hbR).1
    let hiL := p5_mem_S_iL htL hbS
    let hitL := p5_mem_S_itL htL hbS
    let v := firstDiff m b.1 t π hπ hiL hitL ht
    let p := π (v - 1)
    have hfd := firstDiff_spec m b.1 t π hπ hiL hitL ht
    have hvpos : 1 ≤ v := firstDiff_pos m b.1 t π hπ hiL hitL ht
      ((p5_Dx0_eq_zero_iff m π b.1 t).mp (p5_mem_S_Dx0 hbS))
    have hpm : p < m := hπ.1 (v - 1) (by omega)
    have hpv : p = π (v - 1) := rfl
    have hEq : ∀ u < v, d3 (π u) b.1 = d3 (π u) (b.1 + t) :=
      fun u hu => firstDiff_min m b.1 t π hπ hiL hitL ht hu
    have hd : d3 p b.1 = d3 p (b.1 + t) := p5_p_eq hfd.1 hvpos hpv hEq
    have hpval : p5_p m t π hπ ht b.1 = p := p5_p_eq_val m t b.1 π hπ ht hiL hitL
    dsimp [invFun]
    rw [hpval]
    apply Finset.mem_filter.mpr
    constructor
    · have hb0 : rep p 0 b.1 = b.1 :=
        rep_of_digit_zero p b.1 (by rw [← hpval]; exact (Finset.mem_filter.mp hbR).2)
      simpa [hb0] using (p5_orbit_lt htL hpm b.2.isLt (p5_mem_S_lt hbS) hd)
    · have hb0 : rep p 0 b.1 = b.1 :=
        rep_of_digit_zero p b.1 (by rw [← hpval]; exact (Finset.mem_filter.mp hbR).2)
      simpa [hb0] using (p5_orbit_Dx0 hpm b.2.isLt hd (p5_mem_S_Dx0 hbS))
  have hleft : ∀ a (ha : a ∈ p5_S m t π), invFun (toFun a ha) = a := by
    intro a ha
    dsimp [invFun, toFun]
    rw [p5_p_sigma m t a π hπ ht htL ha]
    exact rep_restore (p5_p m t π hπ ht a) a
  have hright : ∀ b (hb : b ∈ R ×ˢ (Finset.univ : Finset (Fin 3))),
      toFun (invFun b) (hj b hb) = b := by
    intro b hb
    have hbR : b.1 ∈ R := (Finset.mem_product.mp hb).1
    have hbS : b.1 ∈ p5_S m t π := (Finset.mem_filter.mp hbR).1
    have hb_d3 : d3 (p5_p m t π hπ ht b.1) b.1 = 0 := (Finset.mem_filter.mp hbR).2
    have hb0 : rep (p5_p m t π hπ ht b.1) 0 b.1 = b.1 :=
      rep_of_digit_zero (p5_p m t π hπ ht b.1) b.1 hb_d3
    have hp_inv : p5_p m t π hπ ht (invFun b) = p5_p m t π hπ ht b.1 := by
      dsimp [invFun]
      simpa [hb0] using (p5_p_orbit m t b.1 b.2.val π hπ ht htL hbS b.2.isLt)
    apply Prod.ext
    · dsimp [toFun, p5_sigma]
      rw [hp_inv]
      rw [rep_head_zero (p5_p m t π hπ ht b.1) b.2.val b.1 b.2.isLt]
      exact rep_of_digit_zero (p5_p m t π hπ ht b.1) b.1 hb_d3
    · apply Fin.ext
      dsimp [toFun]
      rw [hp_inv]
      exact rep_digit_p (p5_p m t π hπ ht b.1) b.2.val b.1 b.2.isLt
  have hbij :
      (∑ i ∈ p5_S m t π, p5_ω (p5_F m α π c d d0 i t)) =
      ∑ b ∈ R ×ˢ (Finset.univ : Finset (Fin 3)),
        p5_ω (p5_F m α π c d d0 (invFun b) t) := by
    refine Finset.sum_bij' toFun (fun b _ => invFun b) hi hj hleft hright ?_
    intro a ha
    rw [hleft a ha]
  rw [hbij]
  rw [Finset.sum_product]
  simp only [invFun]
  apply Finset.sum_eq_zero
  intro i₀ hi₀
  exact p5_single_orbit_sum m t α hα π hπ c d d0 ht htL i₀ hi₀

lemma p5_corrSet_pos_zero (m t : ℕ) (α : ZMod 3) (hα : IsUnit α) (π : ℕ → ℕ)
    (hπ : IsPermRange π m) (c d : ℕ → ZMod 3) (d0 : ZMod 3)
    (ht : 0 < t) (htL : t < 3 ^ m) :
    corrSet (p5_A m α π c d d0) (p5_A m α π c d d0) (3 ^ m) (t : ℤ) = 0 := by
  rw [p5_corrSet_pos_reduce m t α π c d d0 ht htL]
  change 3 * (∑ i ∈ p5_S m t π, p5_ω (p5_F m α π c d d0 i t)) = 0
  rw [p5_sum_S_zero m t α hα π hπ c d d0 ht htL, mul_zero]

theorem prove_claim_5 : Audit.A3351.claim_5 := by
  intro m hm α hα π hπ c d d0 τ hτ
  let L := 3 ^ m
  let A := p5_A m α π c d d0
  change corrSet A A L τ = 0
  by_cases hle : L ≤ τ.natAbs
  · exact aux_corrSet_eq_zero_of_le_natAbs A A τ hle
  have hlt : τ.natAbs < L := by omega
  by_cases hτpos : (0 : ℤ) ≤ τ
  · have ht0 : 0 < τ.toNat := by
      rw [aux_toNat_eq_natAbs_of_nonneg hτpos]
      exact Nat.pos_of_ne_zero (fun hz => hτ (Int.natAbs_eq_zero.mp hz))
    have htL : τ.toNat < L := by
      rw [aux_toNat_eq_natAbs_of_nonneg hτpos]
      exact hlt
    have hτeq : (τ.toNat : ℤ) = τ := by
      rw [aux_toNat_eq_natAbs_of_nonneg hτpos, Int.natAbs_of_nonneg hτpos]
    rw [← hτeq]
    exact p5_corrSet_pos_zero m τ.toNat α hα π hπ c d d0 ht0 htL
  · have ht0 : 0 < (-τ).toNat := by
      have hne : (-τ).toNat ≠ 0 := by
        intro hz
        have hle0 : -τ ≤ 0 := Int.toNat_eq_zero.mp hz
        have hge0 : 0 ≤ -τ := by omega
        exact hτ (by omega)
      omega
    have htL : (-τ).toNat < L := by
      have h : (-τ).toNat = τ.natAbs := by
        rw [aux_toNat_eq_natAbs_of_nonneg (by omega : (0 : ℤ) ≤ -τ), Int.natAbs_neg]
      rw [h]
      exact hlt
    have hτeq : τ = -(((-τ).toNat : ℕ) : ℤ) := by
      have h : (((-τ).toNat : ℕ) : ℤ) = -τ := Int.toNat_of_nonneg (by omega)
      omega
    rw [hτeq]
    rw [p5_corrSet_neg A L ((-τ).toNat)]
    rw [p5_corrSet_pos_zero m (-τ).toNat α hα π hπ c d d0 ht0 htL, star_zero]

end Sub.S9824
