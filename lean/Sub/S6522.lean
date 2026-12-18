import Audit.A4067
import Audit.A4067s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6522

open scoped BigOperators Classical

private lemma xi_two_eq : Audit.A4067.xi 2 = -1 := by
  unfold Audit.A4067.xi
  have h : 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
    push_cast; field_simp
  rw [h, Complex.exp_pi_mul_I]

private lemma xi_pow_mul_star {q : ℕ} [NeZero q] (x y : ZMod q) :
    Audit.A4067.xi q ^ x.val * star (Audit.A4067.xi q ^ y.val) =
      Audit.A4067.xi q ^ (x - y).val := by
  unfold Audit.A4067.xi
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have hconj : (starRingEnd ℂ) ((y.val : ℂ) * (2 * ↑Real.pi * Complex.I / (q : ℂ))) =
      -((y.val : ℂ) * (2 * ↑Real.pi * Complex.I / (q : ℂ))) := by
    simp only [map_mul, map_div₀, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj]
  have hmod : (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ZMod q) = ((x - y).val : ZMod q) := by
    simp [ZMod.natCast_zmod_val]
  have hdvd : (q : ℤ) ∣ ((x.val : ℤ) - (y.val : ℤ)) - ((x - y).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero]
    simpa using hmod
  obtain ⟨k, hk⟩ := hdvd
  have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hexp : (x.val : ℂ) * (2 * ↑Real.pi * Complex.I / (q : ℂ)) +
      -((y.val : ℂ) * (2 * ↑Real.pi * Complex.I / (q : ℂ))) =
      ((x - y).val : ℂ) * (2 * ↑Real.pi * Complex.I / (q : ℂ)) +
        (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    have hkc : ((x.val : ℂ) - (y.val : ℂ)) = ((x - y).val : ℂ) + (q : ℂ) * (k : ℂ) := by
      exact_mod_cast (show (x.val : ℤ) - (y.val : ℤ) = ((x - y).val : ℤ) + (q : ℤ) * k by omega)
    calc (x.val : ℂ) * (2 * ↑Real.pi * Complex.I / (q : ℂ)) +
          -((y.val : ℂ) * (2 * ↑Real.pi * Complex.I / (q : ℂ)))
        = ((x.val : ℂ) - (y.val : ℂ)) * (2 * ↑Real.pi * Complex.I / (q : ℂ)) := by ring
      _ = (((x - y).val : ℂ) + (q : ℂ) * (k : ℂ)) * (2 * ↑Real.pi * Complex.I / (q : ℂ)) := by
          rw [hkc]
      _ = ((x - y).val : ℂ) * (2 * ↑Real.pi * Complex.I / (q : ℂ)) +
            (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          field_simp [hqne]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma xi_pow_add_half {q : ℕ} [NeZero q] (heven : Even q) (z : ZMod q) :
    Audit.A4067.xi q ^ (z + ((q / 2 : ℕ) : ZMod q)).val = -(Audit.A4067.xi q ^ z.val) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨r, hr⟩ := heven
  have hhalf : q / 2 = r := by omega
  have hmod : (((z.val : ℤ) + (r : ℤ) : ℤ) : ZMod q) = ((z + ((q / 2 : ℕ) : ZMod q)).val : ZMod q) := by
    simp [ZMod.natCast_zmod_val, hhalf]
  have hdvd : (q : ℤ) ∣ ((z + ((q / 2 : ℕ) : ZMod q)).val : ℤ) - ((z.val : ℤ) + (r : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero]
    simpa using hmod.symm
  obtain ⟨k, hk⟩ := hdvd
  have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hq2r : (q : ℂ) = 2 * (r : ℂ) := by exact_mod_cast (show q = 2 * r by omega)
  unfold Audit.A4067.xi
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hkc : ((z + ((q / 2 : ℕ) : ZMod q)).val : ℂ) =
      (z.val : ℂ) + (r : ℂ) + (q : ℂ) * (k : ℂ) := by
    exact_mod_cast (show ((z + ((q / 2 : ℕ) : ZMod q)).val : ℤ) =
      (z.val : ℤ) + (r : ℤ) + (q : ℤ) * k by omega)
  have hexp : ((z + ((q / 2 : ℕ) : ZMod q)).val : ℂ) * (2 * ↑Real.pi * Complex.I / (q : ℂ)) =
      ((z.val : ℂ) * (2 * ↑Real.pi * Complex.I / (q : ℂ)) + ↑Real.pi * Complex.I) +
        (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [hkc]
    have hrne : (r : ℂ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq2r
      exact hqne hq2r
    rw [hq2r]
    field_simp [hrne]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

private lemma xi_pow_self_mul_star {q : ℕ} [NeZero q] (x : ZMod q) :
    Audit.A4067.xi q ^ x.val * star (Audit.A4067.xi q ^ x.val) = 1 := by
  rw [xi_pow_mul_star, sub_self, ZMod.val_zero, pow_zero]

private lemma sum_neg_of_invol {S : Finset ℕ} {f : ℕ → ℂ} {inv : ℕ → ℕ}
    (hmem : ∀ x ∈ S, inv x ∈ S)
    (hinv : ∀ x ∈ S, inv (inv x) = x)
    (hneg : ∀ x ∈ S, f (inv x) = -f x) :
    ∑ x ∈ S, f x = 0 := by
  have h1 : ∑ x ∈ S, f x = ∑ x ∈ S, f (inv x) := by
    refine Finset.sum_bij (fun x _ => inv x) hmem ?_ ?_ (fun x hx => congrArg f (hinv x hx).symm)
    · intro a ha b hb hab
      have := congrArg inv hab
      rwa [hinv a ha, hinv b hb] at this
    · intro b hb
      exact ⟨inv b, hmem b hb, hinv b hb⟩
  have h2 : ∑ x ∈ S, f (inv x) = -(∑ x ∈ S, f x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hneg
  have h3 : (2 : ℂ) * (∑ x ∈ S, f x) = 0 := by
    linear_combination h1 + h2
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

private def flipBit (g p : ℕ) : ℕ :=
  if (g / 2 ^ p) % 2 = 0 then g + 2 ^ p else g - 2 ^ p

private lemma flipBit_lt {m g p : ℕ} (hg : g < 2 ^ m) (hp : p < m) :
    flipBit g p < 2 ^ m := by
  unfold flipBit
  split_ifs with h0
  · have hdiv : g / 2 ^ (p + 1) < 2 ^ (m - (p + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (p + 1)), ← pow_add]
      have hm : m - (p + 1) + (p + 1) = m := by omega
      rwa [hm]
    have hrem : g % 2 ^ (p + 1) < 2 ^ p := by
      have hlt2 : (g % 2 ^ (p + 1)) / 2 ^ p < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p), mul_comm, ← pow_succ]
        exact Nat.mod_lt g (Nat.two_pow_pos (p + 1))
      have h1 : g / 2 ^ p % 2 = (g % 2 ^ (p + 1)) / 2 ^ p := by
        have hdecomp := (Nat.div_add_mod g (2 ^ (p + 1))).symm
        have h2 : g / 2 ^ p = 2 * (g / 2 ^ (p + 1)) + (g % 2 ^ (p + 1)) / 2 ^ p := by
          have h3 : g = 2 ^ p * (2 * (g / 2 ^ (p + 1))) + g % 2 ^ (p + 1) := by
            rw [pow_succ, mul_assoc] at hdecomp; exact hdecomp
          conv_lhs => rw [h3]
          rw [Nat.mul_add_div (Nat.two_pow_pos p)]
        rw [h2, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt2]
      rw [h1] at h0
      have hq0 : (g % 2 ^ (p + 1)) / 2 ^ p = 0 := by omega
      exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos p)).mp hq0
    have hdecomp := (Nat.div_add_mod g (2 ^ (p + 1))).symm
    have hbound : (g / 2 ^ (p + 1) + 1) * 2 ^ (p + 1) ≤ 2 ^ m := by
      have hle : g / 2 ^ (p + 1) + 1 ≤ 2 ^ (m - (p + 1)) := by omega
      calc (g / 2 ^ (p + 1) + 1) * 2 ^ (p + 1)
          ≤ 2 ^ (m - (p + 1)) * 2 ^ (p + 1) := Nat.mul_le_mul_right _ hle
        _ = 2 ^ m := by rw [← pow_add, show m - (p + 1) + (p + 1) = m by omega]
    have hstep : g + 2 ^ p < (g / 2 ^ (p + 1) + 1) * 2 ^ (p + 1) := by
      have hpow : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [pow_succ]; ring
      have hmul : (g / 2 ^ (p + 1) + 1) * 2 ^ (p + 1) =
          2 ^ (p + 1) * (g / 2 ^ (p + 1)) + 2 ^ (p + 1) := by ring
      conv_lhs => rw [hdecomp]
      rw [hmul]
      omega
    omega
  · have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
    omega

private lemma flipBit_bit_self (g p : ℕ) :
    (flipBit g p / 2 ^ p) % 2 = 1 - (g / 2 ^ p) % 2 := by
  unfold flipBit
  split_ifs with h0
  · rw [Nat.add_div_right _ (Nat.two_pow_pos p)]
    omega
  · have hge : 2 ^ p ≤ g := by
      by_contra hlt
      have : g / 2 ^ p = 0 := Nat.div_eq_of_lt (by omega)
      omega
    have hsub : (g - 2 ^ p) / 2 ^ p + 1 = g / 2 ^ p := by
      rw [← Nat.add_div_right _ (Nat.two_pow_pos p), Nat.sub_add_cancel hge]
    omega

private lemma flipBit_bit_ne {g p p' : ℕ} (hne : p' ≠ p) :
    (flipBit g p / 2 ^ p') % 2 = (g / 2 ^ p') % 2 := by
  have hge_of_bit1 : (g / 2 ^ p) % 2 ≠ 0 → 2 ^ p ≤ g := by
    intro h1
    by_contra hlt
    have : g / 2 ^ p = 0 := Nat.div_eq_of_lt (by omega)
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdvd : 2 ^ p' ∣ 2 ^ p := Nat.pow_dvd_pow 2 (by omega)
    have hq_even : 2 ∣ 2 ^ p / 2 ^ p' := by
      have hsplit : 2 ^ p = 2 ^ p' * 2 ^ (p - p') := by
        rw [← pow_add, show p' + (p - p') = p by omega]
      rw [hsplit, Nat.mul_div_cancel_left _ (Nat.two_pow_pos p')]
      exact dvd_pow_self 2 (by omega)
    unfold flipBit
    split_ifs with h0
    · rw [Nat.add_div_of_dvd_left hdvd]
      obtain ⟨k, hk⟩ := hq_even
      rw [hk]; omega
    · have hge := hge_of_bit1 h0
      have hsub : (g - 2 ^ p) / 2 ^ p' + 2 ^ p / 2 ^ p' = g / 2 ^ p' := by
        rw [← Nat.add_div_of_dvd_left hdvd, Nat.sub_add_cancel hge]
      obtain ⟨k, hk⟩ := hq_even
      rw [hk] at hsub
      omega
  · have hsame_top : flipBit g p / 2 ^ (p + 1) = g / 2 ^ (p + 1) := by
      have hdecomp := (Nat.div_add_mod g (2 ^ (p + 1))).symm
      have hlt2 : (g % 2 ^ (p + 1)) / 2 ^ p < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos p), mul_comm, ← pow_succ]
        exact Nat.mod_lt g (Nat.two_pow_pos (p + 1))
      have hbit_eq : g / 2 ^ p % 2 = (g % 2 ^ (p + 1)) / 2 ^ p := by
        have h2 : g / 2 ^ p = 2 * (g / 2 ^ (p + 1)) + (g % 2 ^ (p + 1)) / 2 ^ p := by
          have h3 : g = 2 ^ p * (2 * (g / 2 ^ (p + 1))) + g % 2 ^ (p + 1) := by
            rw [pow_succ, mul_assoc] at hdecomp; exact hdecomp
          conv_lhs => rw [h3]
          rw [Nat.mul_add_div (Nat.two_pow_pos p)]
        rw [h2, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt2]
      unfold flipBit
      split_ifs with h0
      · have hrem : g % 2 ^ (p + 1) < 2 ^ p := by
          have : (g % 2 ^ (p + 1)) / 2 ^ p = 0 := by omega
          exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos p)).mp this
        have hsum : g + 2 ^ p = 2 ^ (p + 1) * (g / 2 ^ (p + 1)) + (g % 2 ^ (p + 1) + 2 ^ p) := by
          omega
        have hlt' : g % 2 ^ (p + 1) + 2 ^ p < 2 ^ (p + 1) := by
          have : 2 ^ (p + 1) = 2 ^ p + 2 ^ p := by rw [pow_succ]; ring
          omega
        rw [hsum, Nat.mul_add_div (Nat.two_pow_pos (p + 1)), Nat.div_eq_of_lt hlt', add_zero]
      · have hrem : 2 ^ p ≤ g % 2 ^ (p + 1) := by
          have : 1 ≤ (g % 2 ^ (p + 1)) / 2 ^ p := by omega
          by_contra hlt'
          have : (g % 2 ^ (p + 1)) / 2 ^ p = 0 := Nat.div_eq_of_lt (by omega)
          omega
        have hsub : g - 2 ^ p = 2 ^ (p + 1) * (g / 2 ^ (p + 1)) + (g % 2 ^ (p + 1) - 2 ^ p) := by
          omega
        have hlt' : g % 2 ^ (p + 1) - 2 ^ p < 2 ^ (p + 1) := by
          have := Nat.mod_lt g (Nat.two_pow_pos (p + 1))
          omega
        rw [hsub, Nat.mul_add_div (Nat.two_pow_pos (p + 1)), Nat.div_eq_of_lt hlt', add_zero]
    have hsplit : 2 ^ p' = 2 ^ (p + 1) * 2 ^ (p' - (p + 1)) := by
      rw [← pow_add, show p + 1 + (p' - (p + 1)) = p' by omega]
    rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hsame_top]

private lemma flipBit_invol (g p : ℕ) : flipBit (flipBit g p) p = g := by
  have hb := flipBit_bit_self g p
  by_cases h0 : (g / 2 ^ p) % 2 = 0
  · have h1 : flipBit g p = g + 2 ^ p := if_pos h0
    rw [h1] at hb ⊢
    rw [h0] at hb
    have hne : ((g + 2 ^ p) / 2 ^ p) % 2 ≠ 0 := by omega
    rw [flipBit, if_neg hne]
    omega
  · have h1 : flipBit g p = g - 2 ^ p := if_neg h0
    rw [h1] at hb ⊢
    have hge : 2 ^ p ≤ g := by
      by_contra hlt
      have : g / 2 ^ p = 0 := Nat.div_eq_of_lt (by omega)
      omega
    have h2 : ((g - 2 ^ p) / 2 ^ p) % 2 = 0 := by omega
    rw [flipBit, if_pos h2]
    omega

private lemma flipBit_add {g u p : ℕ} (heq : (g / 2 ^ p) % 2 = ((g + u) / 2 ^ p) % 2) :
    flipBit g p + u = flipBit (g + u) p := by
  unfold flipBit
  split_ifs with h0 h1
  · omega
  · omega
  · omega
  · have hge : 2 ^ p ≤ g := by
      by_contra hlt
      have : g / 2 ^ p = 0 := Nat.div_eq_of_lt (by omega)
      omega
    omega

private lemma eq_of_bits_eq : ∀ {m a b : ℕ}, a < 2 ^ m → b < 2 ^ m →
    (∀ l : ℕ, 1 ≤ l → l ≤ m → Audit.A4067.bit m a l = Audit.A4067.bit m b l) → a = b := by
  intro m
  induction m with
  | zero =>
    intro a b ha hb _
    simp at ha hb
    omega
  | succ m ih =>
    intro a b ha hb hbits
    have hlsb : a % 2 = b % 2 := by
      have h := hbits (m + 1) (by omega) le_rfl
      simpa [Audit.A4067.bit] using h
    have ha' : a / 2 < 2 ^ m := by
      rw [pow_succ] at ha; omega
    have hb' : b / 2 < 2 ^ m := by
      rw [pow_succ] at hb; omega
    have hdiv : a / 2 = b / 2 := ih ha' hb' fun l h1 h2 => by
      have h := hbits l h1 (by omega)
      unfold Audit.A4067.bit at h ⊢
      have hexp : m + 1 - l = (m - l) + 1 := by omega
      rw [hexp, pow_succ, mul_comm _ 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
      exact h
    omega

private lemma perm_surj {m : ℕ} {π : ℕ → ℕ} (hπ : Audit.A4067.IsPermOn m π)
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ π k = j := by
  let f : Fin m → Fin m := fun i =>
    ⟨π (i.val + 1) - 1, by
      have h := hπ.1 (i.val + 1) (by omega) (by omega)
      omega⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := hπ.1 (a.val + 1) (by omega) (by omega)
    have h2 := hπ.1 (b.val + 1) (by omega) (by omega)
    have hval : π (a.val + 1) - 1 = π (b.val + 1) - 1 := congrArg Fin.val hab
    have heq : π (a.val + 1) = π (b.val + 1) := by omega
    have hidx := hπ.2 (a.val + 1) (b.val + 1) (by omega) (by omega) (by omega) (by omega) heq
    exact Fin.ext (by omega)
  have hsurj := Finite.injective_iff_surjective.mp hinj
  obtain ⟨i, hi⟩ := hsurj ⟨j - 1, by omega⟩
  have h1 := hπ.1 (i.val + 1) (by omega) (by omega)
  have hval : π (i.val + 1) - 1 = j - 1 := congrArg Fin.val hi
  exact ⟨i.val + 1, by omega, by omega, by omega⟩

private lemma gdj_isZCP {q m : ℕ} (hq : 0 < q) (heven : Even q) (hm : 1 ≤ m)
    (π : ℕ → ℕ) (hπ : Audit.A4067.IsPermOn m π) (v : ℕ → ZMod q)
    (c d : ℕ → ZMod q)
    (hc : ∀ g : ℕ, c g = ((q / 2 : ℕ) : ZMod q) * ∑ l ∈ Finset.Icc 1 (m - 1),
        (Audit.A4067.bit m g (π l) : ZMod q) * (Audit.A4067.bit m g (π (l + 1)) : ZMod q)
      + ∑ l ∈ Finset.Icc 1 m, v l * (Audit.A4067.bit m g l : ZMod q) + v 0)
    (hd : ∀ g : ℕ, d g = c g + ((q / 2 : ℕ) : ZMod q) * (Audit.A4067.bit m g (π 1) : ZMod q)) :
    Audit.A4067.IsZCP (2 ^ m) (2 ^ m)
      (fun g => Audit.A4067.xi q ^ (c g).val) (fun g => Audit.A4067.xi q ^ (d g).val) := by
  haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  refine ⟨le_rfl, ?_, ?_⟩
  · unfold Audit.A4067.rho1
    have hpos : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by positivity
    simp only [le_refl, hpos, and_self, ↓reduceIte, Int.toNat_zero, Nat.sub_zero, add_zero]
    have hsum1 : ∑ i ∈ Finset.range (2 ^ m),
        Audit.A4067.xi q ^ (c i).val * star (Audit.A4067.xi q ^ (c i).val) = ((2 ^ m : ℕ) : ℂ) := by
      simp only [xi_pow_self_mul_star, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hsum2 : ∑ i ∈ Finset.range (2 ^ m),
        Audit.A4067.xi q ^ (d i).val * star (Audit.A4067.xi q ^ (d i).val) = ((2 ^ m : ℕ) : ℂ) := by
      simp only [xi_pow_self_mul_star, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum1, hsum2]
    ring
  · have hpos_case : ∀ u : ℕ, 0 < u → u < 2 ^ m →
        (∑ g ∈ Finset.range (2 ^ m - u),
          Audit.A4067.xi q ^ (c (g + u)).val * star (Audit.A4067.xi q ^ (c g).val)) +
        (∑ g ∈ Finset.range (2 ^ m - u),
          Audit.A4067.xi q ^ (d (g + u)).val * star (Audit.A4067.xi q ^ (d g).val)) = 0 := by
      intro u hu_pos hu_lt
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ g : ℕ,
          Audit.A4067.xi q ^ (c (g + u)).val * star (Audit.A4067.xi q ^ (c g).val) +
          Audit.A4067.xi q ^ (d (g + u)).val * star (Audit.A4067.xi q ^ (d g).val) =
          if Audit.A4067.bit m (g + u) (π 1) = Audit.A4067.bit m g (π 1) then
            2 * Audit.A4067.xi q ^ (c (g + u) - c g).val
          else 0 := by
        intro g
        rw [xi_pow_mul_star, xi_pow_mul_star, hd (g + u), hd g]
        have hbit_vals : ∀ x, Audit.A4067.bit m x (π 1) = 0 ∨ Audit.A4067.bit m x (π 1) = 1 :=
          fun x => by unfold Audit.A4067.bit; omega
        have hsub : c (g + u) + ((q / 2 : ℕ) : ZMod q) * (Audit.A4067.bit m (g + u) (π 1) : ZMod q) -
            (c g + ((q / 2 : ℕ) : ZMod q) * (Audit.A4067.bit m g (π 1) : ZMod q)) =
            (c (g + u) - c g) + ((q / 2 : ℕ) : ZMod q) *
              ((Audit.A4067.bit m (g + u) (π 1) : ZMod q) - (Audit.A4067.bit m g (π 1) : ZMod q)) := by
          ring
        rw [hsub]
        rcases hbit_vals (g + u) with h1 | h1 <;> rcases hbit_vals g with h2 | h2
        · simp [h1, h2]; ring
        · have hneg : ((q / 2 : ℕ) : ZMod q) * ((0 : ZMod q) - (1 : ZMod q)) =
              ((q / 2 : ℕ) : ZMod q) := by
            obtain ⟨r, hr⟩ := heven
            have hhalf : q / 2 = r := by omega
            have h2r : ((q / 2 : ℕ) : ZMod q) + ((q / 2 : ℕ) : ZMod q) = 0 := by
              rw [← Nat.cast_add, hhalf, ← hr, ZMod.natCast_self]
            linear_combination -h2r
          simp only [h1, h2, Nat.cast_zero, Nat.cast_one, hneg, zero_ne_one, ↓reduceIte]
          rw [xi_pow_add_half heven, add_neg_cancel]
        · simp only [h1, h2, Nat.cast_one, Nat.cast_zero, sub_zero, mul_one, one_ne_zero, ↓reduceIte]
          rw [xi_pow_add_half heven, add_neg_cancel]
        · simp [h1, h2]; ring
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      let S := (Finset.range (2 ^ m - u)).filter
        (fun g => Audit.A4067.bit m (g + u) (π 1) = Audit.A4067.bit m g (π 1))
      change ∑ g ∈ S, (2 : ℂ) * Audit.A4067.xi q ^ (c (g + u) - c g).val = 0
      have hex_diff : ∀ g ∈ S, ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧
          Audit.A4067.bit m (g + u) (π k) ≠ Audit.A4067.bit m g (π k) := by
        intro g hg
        simp only [S, Finset.mem_filter, Finset.mem_range] at hg
        by_contra hall
        push_neg at hall
        have heq_all : ∀ j : ℕ, 1 ≤ j → j ≤ m →
            Audit.A4067.bit m (g + u) j = Audit.A4067.bit m g j := by
          intro j hj1 hjm
          obtain ⟨k, hk1, hkm, rfl⟩ := perm_surj hπ hj1 hjm
          exact hall k hk1 hkm
        have := eq_of_bits_eq (show g + u < 2 ^ m by omega) (show g < 2 ^ m by omega) heq_all
        omega
      let kMin (g : ℕ) : ℕ :=
        if h : ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧
            Audit.A4067.bit m (g + u) (π k) ≠ Audit.A4067.bit m g (π k) then
          Nat.find h
        else 1
      let inv (g : ℕ) : ℕ := flipBit g (m - π (kMin g - 1))
      have hkMin_spec : ∀ g ∈ S,
          2 ≤ kMin g ∧ kMin g ≤ m ∧
          Audit.A4067.bit m (g + u) (π (kMin g)) ≠ Audit.A4067.bit m g (π (kMin g)) ∧
          (∀ l : ℕ, 1 ≤ l → l < kMin g →
            Audit.A4067.bit m (g + u) (π l) = Audit.A4067.bit m g (π l)) := by
        intro g hg
        have hex := hex_diff g hg
        have hkdef : kMin g = Nat.find hex := dif_pos hex
        have hspec := Nat.find_spec hex
        have hmin : ∀ l : ℕ, l < Nat.find hex →
            ¬ (1 ≤ l ∧ l ≤ m ∧ Audit.A4067.bit m (g + u) (π l) ≠ Audit.A4067.bit m g (π l)) :=
          fun l hl => Nat.find_min hex hl
        have hbit1 : Audit.A4067.bit m (g + u) (π 1) = Audit.A4067.bit m g (π 1) :=
          (Finset.mem_filter.mp hg).2
        have hge2 : 2 ≤ Nat.find hex := by
          by_contra hlt2
          have h1 : Nat.find hex = 1 := by omega
          rw [h1] at hspec
          exact hspec.2.2 hbit1
        refine ⟨by omega, by omega, by rw [hkdef]; exact hspec.2.2, fun l hl1 hlt => ?_⟩
        by_contra hne
        exact hmin l (by omega) ⟨hl1, by omega, hne⟩
      have hinv_add : ∀ g ∈ S, inv g + u = flipBit (g + u) (m - π (kMin g - 1)) := by
        intro g hg
        obtain ⟨hge2, hle, _, hprev⟩ := hkMin_spec g hg
        have hEq := hprev (kMin g - 1) (by omega) (by omega)
        exact flipBit_add hEq.symm
      have hinv_mem : ∀ g ∈ S, inv g ∈ S := by
        intro g hg
        obtain ⟨hge2, hle, _, hprev⟩ := hkMin_spec g hg
        have hrange := (Finset.mem_filter.mp hg).1
        rw [Finset.mem_range] at hrange
        have hπk := hπ.1 (kMin g - 1) (by omega) (by omega)
        have hlt_gu : flipBit (g + u) (m - π (kMin g - 1)) < 2 ^ m :=
          flipBit_lt (by omega) (by omega)
        have hlt_inv : inv g + u < 2 ^ m := by rwa [hinv_add g hg]
        simp only [S, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [hinv_add g hg]
        dsimp only [inv]
        unfold Audit.A4067.bit
        by_cases h1 : kMin g - 1 = 1
        · rw [h1]
          rw [flipBit_bit_self, flipBit_bit_self]
          have hb1 : Audit.A4067.bit m (g + u) (π 1) = Audit.A4067.bit m g (π 1) :=
            (Finset.mem_filter.mp hg).2
          unfold Audit.A4067.bit at hb1
          rw [hb1]
        · have hπne : π 1 ≠ π (kMin g - 1) := fun hEq =>
            h1 (hπ.2 1 (kMin g - 1) (by omega) (by omega) (by omega) (by omega) hEq).symm
          have hπ1 := hπ.1 1 (by omega) (by omega)
          have hpne : m - π 1 ≠ m - π (kMin g - 1) := by omega
          rw [flipBit_bit_ne hpne, flipBit_bit_ne hpne]
          exact (Finset.mem_filter.mp hg).2
      have hkMin_inv : ∀ g ∈ S, kMin (inv g) = kMin g := by
        intro g hg
        obtain ⟨hge2, hle, hdiff, hprev⟩ := hkMin_spec g hg
        obtain ⟨hge2', hle', hdiff', hprev'⟩ := hkMin_spec (inv g) (hinv_mem g hg)
        have hsame_bit : ∀ l : ℕ, 1 ≤ l → l ≤ m →
            ((Audit.A4067.bit m (inv g + u) (π l) = Audit.A4067.bit m (inv g) (π l)) ↔
            (Audit.A4067.bit m (g + u) (π l) = Audit.A4067.bit m g (π l))) := by
          intro l hl1 hlm
          rw [hinv_add g hg]
          dsimp only [inv]
          unfold Audit.A4067.bit
          have hπk := hπ.1 (kMin g - 1) (by omega) (by omega)
          have hπl := hπ.1 l hl1 hlm
          by_cases hlk : l = kMin g - 1
          · rw [hlk, flipBit_bit_self, flipBit_bit_self]
            have h1 : (g + u) / 2 ^ (m - π (kMin g - 1)) % 2 < 2 := Nat.mod_lt _ (by omega)
            have h2 : g / 2 ^ (m - π (kMin g - 1)) % 2 < 2 := Nat.mod_lt _ (by omega)
            omega
          · have hπne : π l ≠ π (kMin g - 1) := fun hEq =>
              hlk (hπ.2 l (kMin g - 1) hl1 hlm (by omega) (by omega) hEq)
            have hpne : m - π l ≠ m - π (kMin g - 1) := by omega
            rw [flipBit_bit_ne hpne, flipBit_bit_ne hpne]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hdiff' ((hsame_bit (kMin (inv g)) (by omega) hle').mpr (hprev _ (by omega) hlt))
        · exact hdiff ((hsame_bit (kMin g) (by omega) hle).mp (hprev' _ (by omega) hgt))
      have hinv_invol : ∀ g ∈ S, inv (inv g) = g := by
        intro g hg
        dsimp only [inv]
        rw [hkMin_inv g hg]
        exact flipBit_invol g _
      have hneg : ∀ g ∈ S,
          (2 : ℂ) * Audit.A4067.xi q ^ (c (inv g + u) - c (inv g)).val =
          -((2 : ℂ) * Audit.A4067.xi q ^ (c (g + u) - c g).val) := by
        intro g hg
        obtain ⟨hge2, hle, hdiff, hprev⟩ := hkMin_spec g hg
        let k := kMin g - 1
        have hk1 : 1 ≤ k := by omega
        have hkm : k ≤ m - 1 := by omega
        have hπk := hπ.1 k (by omega) (by omega)
        have hflip_same : ∀ j : ℕ, 1 ≤ j → j ≤ m → j ≠ π k →
            Audit.A4067.bit m (inv g) j = Audit.A4067.bit m g j ∧
            Audit.A4067.bit m (inv g + u) j = Audit.A4067.bit m (g + u) j := by
          intro j hj1 hjm hjne
          rw [hinv_add g hg]
          dsimp only [inv, k] at *
          unfold Audit.A4067.bit
          have hpne : m - j ≠ m - π (kMin g - 1) := by omega
          exact ⟨flipBit_bit_ne hpne, flipBit_bit_ne hpne⟩
        have hflip_k_eq : Audit.A4067.bit m (inv g + u) (π k) = Audit.A4067.bit m (inv g) (π k) := by
          rw [hinv_add g hg]
          dsimp only [inv, k]
          unfold Audit.A4067.bit
          rw [flipBit_bit_self, flipBit_bit_self]
          have hEq := hprev k hk1 (by omega)
          unfold Audit.A4067.bit at hEq
          rw [hEq]
        have hlin_diff :
            (∑ l ∈ Finset.Icc 1 m, v l * (Audit.A4067.bit m (inv g + u) l : ZMod q)) -
            (∑ l ∈ Finset.Icc 1 m, v l * (Audit.A4067.bit m (inv g) l : ZMod q)) =
            (∑ l ∈ Finset.Icc 1 m, v l * (Audit.A4067.bit m (g + u) l : ZMod q)) -
            (∑ l ∈ Finset.Icc 1 m, v l * (Audit.A4067.bit m g l : ZMod q)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [Finset.mem_Icc] at hl
          by_cases hlk : l = π k
          · rw [hlk, hflip_k_eq, hprev k hk1 (by omega), sub_self, sub_self]
          · obtain ⟨hs1, hs2⟩ := hflip_same l hl.1 hl.2 hlk
            rw [hs1, hs2]
        have hquad_diff :
            ((q / 2 : ℕ) : ZMod q) *
              ((∑ l ∈ Finset.Icc 1 (m - 1),
                  (Audit.A4067.bit m (inv g + u) (π l) : ZMod q) *
                    (Audit.A4067.bit m (inv g + u) (π (l + 1)) : ZMod q)) -
               (∑ l ∈ Finset.Icc 1 (m - 1),
                  (Audit.A4067.bit m (inv g) (π l) : ZMod q) *
                    (Audit.A4067.bit m (inv g) (π (l + 1)) : ZMod q))) =
            ((q / 2 : ℕ) : ZMod q) *
              ((∑ l ∈ Finset.Icc 1 (m - 1),
                  (Audit.A4067.bit m (g + u) (π l) : ZMod q) *
                    (Audit.A4067.bit m (g + u) (π (l + 1)) : ZMod q)) -
               (∑ l ∈ Finset.Icc 1 (m - 1),
                  (Audit.A4067.bit m g (π l) : ZMod q) *
                    (Audit.A4067.bit m g (π (l + 1)) : ZMod q))) +
            ((q / 2 : ℕ) : ZMod q) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          have hsub_sum :
              (∑ l ∈ Finset.Icc 1 (m - 1),
                ((Audit.A4067.bit m (inv g + u) (π l) : ZMod q) *
                  (Audit.A4067.bit m (inv g + u) (π (l + 1)) : ZMod q) -
                 (Audit.A4067.bit m (inv g) (π l) : ZMod q) *
                  (Audit.A4067.bit m (inv g) (π (l + 1)) : ZMod q))) -
              (∑ l ∈ Finset.Icc 1 (m - 1),
                ((Audit.A4067.bit m (g + u) (π l) : ZMod q) *
                  (Audit.A4067.bit m (g + u) (π (l + 1)) : ZMod q) -
                 (Audit.A4067.bit m g (π l) : ZMod q) *
                  (Audit.A4067.bit m g (π (l + 1)) : ZMod q))) =
              ((Audit.A4067.bit m (inv g + u) (π k) : ZMod q) *
                (Audit.A4067.bit m (inv g + u) (π (k + 1)) : ZMod q) -
               (Audit.A4067.bit m (inv g) (π k) : ZMod q) *
                (Audit.A4067.bit m (inv g) (π (k + 1)) : ZMod q)) -
              ((Audit.A4067.bit m (g + u) (π k) : ZMod q) *
                (Audit.A4067.bit m (g + u) (π (k + 1)) : ZMod q) -
               (Audit.A4067.bit m g (π k) : ZMod q) *
                (Audit.A4067.bit m g (π (k + 1)) : ZMod q)) := by
            rw [← Finset.sum_sub_distrib]
            rw [Finset.sum_eq_single k]
            · intro l hl hlk
              rw [Finset.mem_Icc] at hl
              by_cases hlk1 : l + 1 = k
              · have hπl := hπ.1 l hl.1 (by omega)
                have hπne : π l ≠ π k := fun hEq =>
                  hlk (hπ.2 l k hl.1 (by omega) hk1 (by omega) hEq)
                obtain ⟨hs1, hs2⟩ := hflip_same (π l) hπl.1 hπl.2 hπne
                have hpl_eq := hprev l hl.1 (by omega)
                have hpk_eq := hprev k hk1 (by omega)
                rw [hlk1, hs1, hs2, hpl_eq, hflip_k_eq, hpk_eq]
                ring
              · have hπl := hπ.1 l hl.1 (by omega)
                have hπl1 := hπ.1 (l + 1) (by omega) (by omega)
                have hne1 : π l ≠ π k := fun hEq =>
                  hlk (hπ.2 l k hl.1 (by omega) hk1 (by omega) hEq)
                have hne2 : π (l + 1) ≠ π k := fun hEq =>
                  hlk1 (hπ.2 (l + 1) k (by omega) (by omega) hk1 (by omega) hEq)
                obtain ⟨hs1, hs2⟩ := hflip_same (π l) hπl.1 hπl.2 hne1
                obtain ⟨ht1, ht2⟩ := hflip_same (π (l + 1)) hπl1.1 hπl1.2 hne2
                rw [hs1, hs2, ht1, ht2]
                ring
            · intro hk_not
              exact absurd (Finset.mem_Icc.mpr ⟨hk1, hkm⟩) hk_not
          have hterm_k :
              ((q / 2 : ℕ) : ZMod q) *
                (((Audit.A4067.bit m (inv g + u) (π k) : ZMod q) *
                  (Audit.A4067.bit m (inv g + u) (π (k + 1)) : ZMod q) -
                 (Audit.A4067.bit m (inv g) (π k) : ZMod q) *
                  (Audit.A4067.bit m (inv g) (π (k + 1)) : ZMod q)) -
                ((Audit.A4067.bit m (g + u) (π k) : ZMod q) *
                  (Audit.A4067.bit m (g + u) (π (k + 1)) : ZMod q) -
                 (Audit.A4067.bit m g (π k) : ZMod q) *
                  (Audit.A4067.bit m g (π (k + 1)) : ZMod q))) =
              ((q / 2 : ℕ) : ZMod q) := by
            have hπk1 := hπ.1 (k + 1) (by omega) (by omega)
            have hne1 : π (k + 1) ≠ π k := fun hEq =>
              (by omega : k + 1 ≠ k) (hπ.2 (k + 1) k (by omega) (by omega) hk1 (by omega) hEq)
            obtain ⟨ht1, ht2⟩ := hflip_same (π (k + 1)) hπk1.1 hπk1.2 hne1
            have hpk_eq := hprev k hk1 (by omega)
            have hk_flip : Audit.A4067.bit m (inv g) (π k) = 1 - Audit.A4067.bit m g (π k) :=
              flipBit_bit_self g (m - π k)
            have hk_vals : Audit.A4067.bit m g (π k) = 0 ∨ Audit.A4067.bit m g (π k) = 1 := by
              unfold Audit.A4067.bit; omega
            have hk1_diff : Audit.A4067.bit m (g + u) (π (k + 1)) ≠
                Audit.A4067.bit m g (π (k + 1)) := by
              have hk1_eq : k + 1 = kMin g := by omega
              rwa [hk1_eq]
            have hk1_vals1 : Audit.A4067.bit m (g + u) (π (k + 1)) = 0 ∨
                Audit.A4067.bit m (g + u) (π (k + 1)) = 1 := by unfold Audit.A4067.bit; omega
            have hk1_vals2 : Audit.A4067.bit m g (π (k + 1)) = 0 ∨
                Audit.A4067.bit m g (π (k + 1)) = 1 := by unfold Audit.A4067.bit; omega
            have h2half : ((q / 2 : ℕ) : ZMod q) + ((q / 2 : ℕ) : ZMod q) = 0 := by
              obtain ⟨r, hr⟩ := heven
              have hhalf : q / 2 = r := by omega
              rw [← Nat.cast_add, hhalf, ← hr, ZMod.natCast_self]
            rw [ht1, ht2, hflip_k_eq, hk_flip, hpk_eq]
            rcases hk_vals with ha | ha <;> rcases hk1_vals1 with hb | hb <;>
              rcases hk1_vals2 with hc' | hc'
            · exact absurd (hb.trans hc'.symm) hk1_diff
            · simp [ha, hb, hc']; linear_combination -h2half
            · simp [ha, hb, hc']
            · exact absurd (hb.trans hc'.symm) hk1_diff
            · exact absurd (hb.trans hc'.symm) hk1_diff
            · simp [ha, hb, hc']
            · simp [ha, hb, hc']; linear_combination -h2half
            · exact absurd (hb.trans hc'.symm) hk1_diff
          have hmul_sub : ((q / 2 : ℕ) : ZMod q) *
              ((∑ l ∈ Finset.Icc 1 (m - 1),
                  ((Audit.A4067.bit m (inv g + u) (π l) : ZMod q) *
                    (Audit.A4067.bit m (inv g + u) (π (l + 1)) : ZMod q) -
                   (Audit.A4067.bit m (inv g) (π l) : ZMod q) *
                    (Audit.A4067.bit m (inv g) (π (l + 1)) : ZMod q))) -
               (∑ l ∈ Finset.Icc 1 (m - 1),
                  ((Audit.A4067.bit m (g + u) (π l) : ZMod q) *
                    (Audit.A4067.bit m (g + u) (π (l + 1)) : ZMod q) -
                   (Audit.A4067.bit m g (π l) : ZMod q) *
                    (Audit.A4067.bit m g (π (l + 1)) : ZMod q)))) =
              ((q / 2 : ℕ) : ZMod q) := by
            rw [hsub_sum]
            exact hterm_k
          linear_combination hmul_sub
        have hcdiff : c (inv g + u) - c (inv g) = (c (g + u) - c g) + ((q / 2 : ℕ) : ZMod q) := by
          rw [hc (inv g + u), hc (inv g), hc (g + u), hc g]
          linear_combination hquad_diff + hlin_diff
        rw [hcdiff, xi_pow_add_half heven]
        ring
      exact sum_neg_of_invol hinv_mem hinv_invol hneg
    intro u hu1 hu2 hune
    unfold Audit.A4067.rho1
    by_cases hup : 0 ≤ u
    · simp only [hup, hu2, and_self, ↓reduceIte]
      exact hpos_case u.toNat (by omega) (by omega)
    · have hneg : -((2 ^ m : ℕ) : ℤ) < u ∧ u < 0 := ⟨hu1, by omega⟩
      have hcond1 : ¬ (0 ≤ u ∧ u < ((2 ^ m : ℕ) : ℤ)) := fun h => hup h.1
      simp only [hcond1, ↓reduceIte, hneg, and_self]
      have hconj := congrArg star (hpos_case (-u).toNat (by omega) (by omega))
      simp only [map_add, map_sum, map_mul, star_star, star_zero] at hconj
      simpa [mul_comm] using hconj

private def a14Int (i : ℕ) : ℤ :=
  if (Audit.A4067.bit 4 i 1 + Audit.A4067.bit 4 i 2 +
      Audit.A4067.bit 4 i 1 * Audit.A4067.bit 4 i 2 +
      Audit.A4067.bit 4 i 1 * Audit.A4067.bit 4 i 3 +
      Audit.A4067.bit 4 i 2 * Audit.A4067.bit 4 i 4 +
      Audit.A4067.bit 4 i 1 * Audit.A4067.bit 4 i 2 * Audit.A4067.bit 4 i 4) % 2 = 0
  then 1 else -1

private def b14Int (i : ℕ) : ℤ :=
  if (Audit.A4067.bit 4 i 2 + Audit.A4067.bit 4 i 4 +
      Audit.A4067.bit 4 i 1 * Audit.A4067.bit 4 i 3 +
      Audit.A4067.bit 4 i 2 * Audit.A4067.bit 4 i 3 +
      Audit.A4067.bit 4 i 3 * Audit.A4067.bit 4 i 4 +
      Audit.A4067.bit 4 i 1 * Audit.A4067.bit 4 i 4 +
      Audit.A4067.bit 4 i 1 * Audit.A4067.bit 4 i 2 * Audit.A4067.bit 4 i 3 +
      Audit.A4067.bit 4 i 1 * Audit.A4067.bit 4 i 2 * Audit.A4067.bit 4 i 4 +
      Audit.A4067.bit 4 i 1 * Audit.A4067.bit 4 i 3 * Audit.A4067.bit 4 i 4) % 2 = 0
  then 1 else -1

private def rho1Int14 (f : ℕ → ℤ) (u : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (14 - u), f (i + u) * f i

private lemma ab14_check_zero : rho1Int14 a14Int 0 + rho1Int14 b14Int 0 = 28 := by decide

private lemma ab14_check_pos : ∀ u : Fin 11,
    rho1Int14 a14Int (u.val + 1) + rho1Int14 b14Int (u.val + 1) = 0 := by decide

private lemma zmod2_xi_eq (n : ℕ) :
    Audit.A4067.xi 2 ^ ((n : ZMod 2).val) = ((if n % 2 = 0 then (1 : ℤ) else -1) : ℂ) := by
  rw [xi_two_eq, ZMod.val_natCast]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private lemma ab14_isZCP (a b : ℕ → ZMod 2)
    (ha : ∀ i : ℕ, a i = (Audit.A4067.bit 4 i 1 : ZMod 2) + (Audit.A4067.bit 4 i 2 : ZMod 2)
        + (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 2 : ZMod 2)
        + (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 3 : ZMod 2)
        + (Audit.A4067.bit 4 i 2 : ZMod 2) * (Audit.A4067.bit 4 i 4 : ZMod 2)
        + (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 2 : ZMod 2) *
            (Audit.A4067.bit 4 i 4 : ZMod 2))
    (hb : ∀ i : ℕ, b i = (Audit.A4067.bit 4 i 2 : ZMod 2) + (Audit.A4067.bit 4 i 4 : ZMod 2)
        + (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 3 : ZMod 2)
        + (Audit.A4067.bit 4 i 2 : ZMod 2) * (Audit.A4067.bit 4 i 3 : ZMod 2)
        + (Audit.A4067.bit 4 i 3 : ZMod 2) * (Audit.A4067.bit 4 i 4 : ZMod 2)
        + (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 4 : ZMod 2)
        + (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 2 : ZMod 2) *
            (Audit.A4067.bit 4 i 3 : ZMod 2)
        + (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 2 : ZMod 2) *
            (Audit.A4067.bit 4 i 4 : ZMod 2)
        + (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 3 : ZMod 2) *
            (Audit.A4067.bit 4 i 4 : ZMod 2)) :
    Audit.A4067.IsZCP 14 12 (fun i => Audit.A4067.xi 2 ^ (a i).val)
      (fun i => Audit.A4067.xi 2 ^ (b i).val) := by
  have ha_eq : ∀ i, Audit.A4067.xi 2 ^ (a i).val = (a14Int i : ℂ) := by
    intro i
    rw [ha i]
    have hcast : ((Audit.A4067.bit 4 i 1 + Audit.A4067.bit 4 i 2 +
        Audit.A4067.bit 4 i 1 * Audit.A4067.bit 4 i 2 +
        Audit.A4067.bit 4 i 1 * Audit.A4067.bit 4 i 3 +
        Audit.A4067.bit 4 i 2 * Audit.A4067.bit 4 i 4 +
        Audit.A4067.bit 4 i 1 * Audit.A4067.bit 4 i 2 * Audit.A4067.bit 4 i 4 : ℕ) : ZMod 2) =
      (Audit.A4067.bit 4 i 1 : ZMod 2) + (Audit.A4067.bit 4 i 2 : ZMod 2) +
        (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 2 : ZMod 2) +
        (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 3 : ZMod 2) +
        (Audit.A4067.bit 4 i 2 : ZMod 2) * (Audit.A4067.bit 4 i 4 : ZMod 2) +
        (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 2 : ZMod 2) *
          (Audit.A4067.bit 4 i 4 : ZMod 2) := by push_cast; rfl
    rw [← hcast, zmod2_xi_eq]
    unfold a14Int
    split_ifs <;> rfl
  have hb_eq : ∀ i, Audit.A4067.xi 2 ^ (b i).val = (b14Int i : ℂ) := by
    intro i
    rw [hb i]
    have hcast : ((Audit.A4067.bit 4 i 2 + Audit.A4067.bit 4 i 4 +
        Audit.A4067.bit 4 i 1 * Audit.A4067.bit 4 i 3 +
        Audit.A4067.bit 4 i 2 * Audit.A4067.bit 4 i 3 +
        Audit.A4067.bit 4 i 3 * Audit.A4067.bit 4 i 4 +
        Audit.A4067.bit 4 i 1 * Audit.A4067.bit 4 i 4 +
        Audit.A4067.bit 4 i 1 * Audit.A4067.bit 4 i 2 * Audit.A4067.bit 4 i 3 +
        Audit.A4067.bit 4 i 1 * Audit.A4067.bit 4 i 2 * Audit.A4067.bit 4 i 4 +
        Audit.A4067.bit 4 i 1 * Audit.A4067.bit 4 i 3 * Audit.A4067.bit 4 i 4 : ℕ) : ZMod 2) =
      (Audit.A4067.bit 4 i 2 : ZMod 2) + (Audit.A4067.bit 4 i 4 : ZMod 2) +
        (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 3 : ZMod 2) +
        (Audit.A4067.bit 4 i 2 : ZMod 2) * (Audit.A4067.bit 4 i 3 : ZMod 2) +
        (Audit.A4067.bit 4 i 3 : ZMod 2) * (Audit.A4067.bit 4 i 4 : ZMod 2) +
        (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 4 : ZMod 2) +
        (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 2 : ZMod 2) *
          (Audit.A4067.bit 4 i 3 : ZMod 2) +
        (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 2 : ZMod 2) *
          (Audit.A4067.bit 4 i 4 : ZMod 2) +
        (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 3 : ZMod 2) *
          (Audit.A4067.bit 4 i 4 : ZMod 2) := by push_cast; rfl
    rw [← hcast, zmod2_xi_eq]
    unfold b14Int
    split_ifs <;> rfl
  refine ⟨by norm_num, ?_, ?_⟩
  · unfold Audit.A4067.rho1
    have hpos14 : (0 : ℤ) < ((14 : ℕ) : ℤ) := by norm_num
    simp only [ha_eq, hb_eq, le_refl, hpos14, and_self, ↓reduceIte, Int.toNat_zero,
      Nat.sub_zero, add_zero, Complex.star_def, map_intCast]
    have h := congrArg (Int.cast (R := ℂ)) ab14_check_zero
    unfold rho1Int14 at h
    push_cast at h
    simp only [Nat.sub_zero, add_zero] at h
    rw [h]
    norm_num
  · intro u hu1 hu2 hune
    unfold Audit.A4067.rho1
    simp only [ha_eq, hb_eq, Complex.star_def, map_intCast]
    by_cases hup : 0 ≤ u
    · have hlt : u < ((14 : ℕ) : ℤ) := by omega
      simp only [hup, hlt, and_self, ↓reduceIte]
      have hu_nat : u.toNat - 1 < 11 := by omega
      have h := congrArg (Int.cast (R := ℂ)) (ab14_check_pos ⟨u.toNat - 1, hu_nat⟩)
      have heq : (u.toNat - 1) + 1 = u.toNat := by omega
      rw [heq] at h
      unfold rho1Int14 at h
      push_cast at h
      exact h
    · have hneg : -((14 : ℕ) : ℤ) < u ∧ u < 0 := ⟨by omega, by omega⟩
      have hcond1 : ¬ (0 ≤ u ∧ u < ((14 : ℕ) : ℤ)) := fun h => hup h.1
      simp only [hcond1, ↓reduceIte, hneg, and_self]
      have hu_nat : (-u).toNat - 1 < 11 := by omega
      have h := congrArg (Int.cast (R := ℂ)) (ab14_check_pos ⟨(-u).toNat - 1, hu_nat⟩)
      have heq : ((-u).toNat - 1) + 1 = (-u).toNat := by omega
      rw [heq] at h
      unfold rho1Int14 at h
      push_cast at h
      simpa [mul_comm] using h

private lemma sum_shift_eq {L : ℕ} (f : ℕ → ℕ → ℂ) (u : ℤ) :
    (∑ i : Fin L, if 0 ≤ (i : ℤ) + u ∧ (i : ℤ) + u < (L : ℤ) then
        f ((i : ℤ) + u).toNat i.val else 0) =
    if 0 ≤ u ∧ u < (L : ℤ) then
      ∑ i ∈ Finset.range (L - u.toNat), f (i + u.toNat) i
    else if -(L : ℤ) < u ∧ u < 0 then
      ∑ i ∈ Finset.range (L - (-u).toNat), f i (i + (-u).toNat)
    else 0 := by
  split_ifs with hpos hneg
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_range]; omega
    · intro a _ b _ hab; exact Fin.ext hab
    · intro b hb
      rw [Finset.mem_range] at hb
      refine ⟨⟨b, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      congr 1; omega
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => ((i : ℤ) + u).toNat) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Finset.mem_range]; omega
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (by omega)
    · intro b hb
      rw [Finset.mem_range] at hb
      refine ⟨⟨b + (-u).toNat, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      congr 1; omega
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    omega

private lemma rho2_eq_aacf2D {L₁ L₂ : ℕ} (C : ℕ → ℕ → ℂ) (u₁ u₂ : ℤ) :
    Audit.A4067.rho2 L₁ L₂ C u₁ u₂ =
      Audit.A4067s8.aacf2D (fun (i : Fin L₁) (g : Fin L₂) => C i.val g.val) u₁ u₂ := by
  unfold Audit.A4067s8.aacf2D Audit.A4067.rho2
  simp only [dite_eq_ite]
  have hinner : ∀ i : Fin L₁,
      (∑ g : Fin L₂,
        if 0 ≤ (g : ℤ) + u₂ ∧ (g : ℤ) + u₂ < (L₂ : ℤ) then
          C ((i : ℤ) + u₁).toNat ((g : ℤ) + u₂).toNat * star (C i.val g.val)
        else 0) =
      if 0 ≤ u₂ ∧ u₂ < (L₂ : ℤ) then
        ∑ g ∈ Finset.range (L₂ - u₂.toNat), C ((i : ℤ) + u₁).toNat (g + u₂.toNat) * star (C i.val g)
      else if -(L₂ : ℤ) < u₂ ∧ u₂ < 0 then
        ∑ g ∈ Finset.range (L₂ - (-u₂).toNat), C ((i : ℤ) + u₁).toNat g * star (C i.val (g + (-u₂).toNat))
      else 0 := fun i => sum_shift_eq (fun a b => C ((i : ℤ) + u₁).toNat a * star (C i.val b)) u₂
  have hrhs :
      (∑ i : Fin L₁, ∑ g : Fin L₂,
        if 0 ≤ (i : ℤ) + u₁ ∧ (i : ℤ) + u₁ < (L₁ : ℤ) then
          if 0 ≤ (g : ℤ) + u₂ ∧ (g : ℤ) + u₂ < (L₂ : ℤ) then
            C ((i : ℤ) + u₁).toNat ((g : ℤ) + u₂).toNat * star (C i.val g.val)
          else 0
        else 0) =
      ∑ i : Fin L₁, if 0 ≤ (i : ℤ) + u₁ ∧ (i : ℤ) + u₁ < (L₁ : ℤ) then
        (if 0 ≤ u₂ ∧ u₂ < (L₂ : ℤ) then
          ∑ g ∈ Finset.range (L₂ - u₂.toNat), C ((i : ℤ) + u₁).toNat (g + u₂.toNat) * star (C i.val g)
        else if -(L₂ : ℤ) < u₂ ∧ u₂ < 0 then
          ∑ g ∈ Finset.range (L₂ - (-u₂).toNat), C ((i : ℤ) + u₁).toNat g * star (C i.val (g + (-u₂).toNat))
        else 0)
      else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : 0 ≤ (i : ℤ) + u₁ ∧ (i : ℤ) + u₁ < (L₁ : ℤ)
    · simp only [h1, ↓reduceIte]
      exact hinner i
    · simp only [h1, ↓reduceIte, Finset.sum_const_zero]
  rw [hrhs]
  by_cases h2p : 0 ≤ u₂ ∧ u₂ < (L₂ : ℤ)
  · have h2n : ¬ (-(L₂ : ℤ) < u₂ ∧ u₂ < 0) := fun h => by omega
    simp only [h2p, ↓reduceIte]
    have hshift := sum_shift_eq (L := L₁) (fun a b => ∑ g ∈ Finset.range (L₂ - u₂.toNat), C a (g + u₂.toNat) * star (C b g)) u₁
    by_cases h1p : 0 ≤ u₁ ∧ u₁ < (L₁ : ℤ)
    · simp only [h1p, h2p, h2n, and_self, and_true, true_and, and_false, false_and, ↓reduceIte] at hshift ⊢
      exact hshift.symm
    · by_cases h1n : -(L₁ : ℤ) < u₁ ∧ u₁ < 0
      · simp only [h1p, h1n, h2p, h2n, and_self, and_true, true_and, and_false, false_and, ↓reduceIte] at hshift ⊢
        exact hshift.symm
      · simp only [h1p, h1n, h2p, h2n, and_self, and_true, true_and, and_false, false_and, ↓reduceIte] at hshift ⊢
        exact hshift.symm
  · by_cases h2n : -(L₂ : ℤ) < u₂ ∧ u₂ < 0
    · simp only [h2p, h2n, ↓reduceIte]
      have hshift := sum_shift_eq (L := L₁) (fun a b => ∑ g ∈ Finset.range (L₂ - (-u₂).toNat), C a g * star (C b (g + (-u₂).toNat))) u₁
      by_cases h1p : 0 ≤ u₁ ∧ u₁ < (L₁ : ℤ)
      · simp only [h1p, h2p, h2n, and_self, and_true, true_and, and_false, false_and, ↓reduceIte] at hshift ⊢
        exact hshift.symm
      · by_cases h1n : -(L₁ : ℤ) < u₁ ∧ u₁ < 0
        · simp only [h1p, h1n, h2p, h2n, and_self, and_true, true_and, and_false, false_and, ↓reduceIte] at hshift ⊢
          exact hshift.symm
        · simp only [h1p, h1n, h2p, h2n, and_self, and_true, true_and, and_false, false_and, ↓reduceIte] at hshift ⊢
          exact hshift.symm
    · simp [h2p, h2n]

private lemma isZCAP_iff {L₁ L₂ Z₁ Z₂ : ℕ} (C D : ℕ → ℕ → ℂ) :
    Audit.A4067.IsZCAP L₁ L₂ Z₁ Z₂ C D ↔
      Audit.A4067s8.IsZCAP Z₁ Z₂
        (fun (i : Fin L₁) (g : Fin L₂) => C i.val g.val)
        (fun (i : Fin L₁) (g : Fin L₂) => D i.val g.val) := by
  unfold Audit.A4067.IsZCAP Audit.A4067s8.IsZCAP
  simp only [rho2_eq_aacf2D, not_and_or]

private lemma fT2_eq_lemma6S {q m : ℕ} (hm : 0 < m)
    (π : Equiv.Perm (Fin m)) (π' : ℕ → ℕ)
    (hπ_eq : ∀ l : Fin m, π' (l.val + 1) = (π l).val + 1)
    (v₀ : ZMod q) (v : Fin m → ZMod q) (v' : ℕ → ZMod q)
    (hv0 : v' 0 = v₀) (hv_eq : ∀ l : Fin m, v' (l.val + 1) = v l)
    (i : Fin 14) (g : Fin (2 ^ m)) :
    Audit.A4067.fT2 q m π' v' i.val g.val =
      Audit.A4067s8.lemma6S q m hm π v₀ v i g := by
  unfold Audit.A4067.fT2 Audit.A4067s8.lemma6S Audit.A4067s8.binDigit Audit.A4067.bit
  have hquad :
      (∑ l ∈ Finset.Icc 1 (m - 1),
        ((g.val / 2 ^ (m - π' l) % 2 : ℕ) : ZMod q) *
          ((g.val / 2 ^ (m - π' (l + 1)) % 2 : ℕ) : ZMod q)) =
      ∑ l : Fin (m - 1),
        ((g.val / 2 ^ (m - 1 - (π ⟨l.val, by omega⟩).val) % 2 : ℕ) : ZMod q) *
          ((g.val / 2 ^ (m - 1 - (π ⟨l.val + 1, by omega⟩).val) % 2 : ℕ) : ZMod q) := by
    refine Finset.sum_bij (fun l hl => ⟨l - 1, by rw [Finset.mem_Icc] at hl; omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      have : a - 1 = b - 1 := congrArg Fin.val hab
      omega
    · intro b _
      refine ⟨b.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (Nat.add_sub_cancel _ 1)⟩
    · intro l hl
      rw [Finset.mem_Icc] at hl
      have h1 := hπ_eq ⟨l - 1, by omega⟩
      have h2 := hπ_eq ⟨l, by omega⟩
      have hl1 : l - 1 + 1 = l := by omega
      have h1' : π' l = (π ⟨l - 1, by omega⟩).val + 1 := by simpa [hl1] using h1
      have h2' : π' (l + 1) = (π ⟨l, by omega⟩).val + 1 := h2
      have heq1 : m - π' l = m - 1 - (π ⟨l - 1, by omega⟩).val := by omega
      have heq2 : m - π' (l + 1) = m - 1 - (π ⟨l, by omega⟩).val := by omega
      have hfin : (⟨(l - 1) + 1, by omega⟩ : Fin m) = ⟨l, by omega⟩ := Fin.ext hl1
      rw [heq1, heq2, hfin]
  have hlin :
      (∑ l ∈ Finset.Icc 1 m, v' l * ((g.val / 2 ^ (m - l) % 2 : ℕ) : ZMod q)) =
      ∑ l : Fin m, v l * ((g.val / 2 ^ (m - 1 - l.val) % 2 : ℕ) : ZMod q) := by
    refine Finset.sum_bij (fun l hl => ⟨l - 1, by rw [Finset.mem_Icc] at hl; omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      have : a - 1 = b - 1 := congrArg Fin.val hab
      omega
    · intro b _
      refine ⟨b.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (Nat.add_sub_cancel _ 1)⟩
    · intro l hl
      rw [Finset.mem_Icc] at hl
      have hl1 : l - 1 + 1 = l := by omega
      have hv1 : v' l = v ⟨l - 1, by omega⟩ := by simpa [hl1] using hv_eq ⟨l - 1, by omega⟩
      have heq : m - l = m - 1 - (l - 1) := by omega
      rw [hv1, heq]
  have hsumV : (∑ l ∈ Finset.Icc 1 m, v' l) = ∑ l : Fin m, v l := by
    refine Finset.sum_bij (fun l hl => ⟨l - 1, by rw [Finset.mem_Icc] at hl; omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      have : a - 1 = b - 1 := congrArg Fin.val hab
      omega
    · intro b _
      refine ⟨b.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext (Nat.add_sub_cancel _ 1)⟩
    · intro l hl
      rw [Finset.mem_Icc] at hl
      have hl1 : l - 1 + 1 = l := by omega
      simpa [hl1] using hv_eq ⟨l - 1, by omega⟩
  have hπm : m - π' m = m - 1 - (π ⟨m - 1, by omega⟩).val := by
    have h := hπ_eq ⟨m - 1, by omega⟩
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1] at h
    omega
  rw [hquad, hlin, hsumV, hv0, hπm]
  simp only [show 2 ^ (4 - 1) = 8 by norm_num, show 2 ^ (4 - 2) = 4 by norm_num,
    show 2 ^ (4 - 3) = 2 by norm_num, show 2 ^ (4 - 4) = 1 by norm_num, Nat.div_one]
  ring

theorem solution : Audit.A4067.claim_8 ↔ Audit.A4067s8.claim_1 := by
  constructor
  · intro h q m hq heven hm π v₀ v
    let π' : ℕ → ℕ := fun k => if hk : 1 ≤ k ∧ k ≤ m then (π ⟨k - 1, by omega⟩).val + 1 else k
    have hπ' : Audit.A4067.IsPermOn m π' := by
      refine ⟨fun k hk1 hkm => ?_, fun k₁ k₂ h11 h12 h21 h22 heq => ?_⟩
      · simp only [π', hk1, hkm, and_self, ↓reduceDIte]
        have := (π ⟨k - 1, by omega⟩).isLt
        omega
      · simp only [π', h11, h12, h21, h22, and_self, ↓reduceDIte] at heq
        have hfin : π ⟨k₁ - 1, by omega⟩ = π ⟨k₂ - 1, by omega⟩ := Fin.ext (by omega)
        have harg : (⟨k₁ - 1, by omega⟩ : Fin m) = ⟨k₂ - 1, by omega⟩ := π.injective hfin
        have hval := congrArg Fin.val harg
        dsimp at hval
        omega
    let v' : ℕ → ZMod q := fun k => if hk : 1 ≤ k ∧ k ≤ m then v ⟨k - 1, by omega⟩ else v₀
    let a : ℕ → ZMod 2 := fun i =>
      (Audit.A4067.bit 4 i 1 : ZMod 2) + (Audit.A4067.bit 4 i 2 : ZMod 2)
      + (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 2 : ZMod 2)
      + (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 3 : ZMod 2)
      + (Audit.A4067.bit 4 i 2 : ZMod 2) * (Audit.A4067.bit 4 i 4 : ZMod 2)
      + (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 2 : ZMod 2) *
          (Audit.A4067.bit 4 i 4 : ZMod 2)
    let b : ℕ → ZMod 2 := fun i =>
      (Audit.A4067.bit 4 i 2 : ZMod 2) + (Audit.A4067.bit 4 i 4 : ZMod 2)
      + (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 3 : ZMod 2)
      + (Audit.A4067.bit 4 i 2 : ZMod 2) * (Audit.A4067.bit 4 i 3 : ZMod 2)
      + (Audit.A4067.bit 4 i 3 : ZMod 2) * (Audit.A4067.bit 4 i 4 : ZMod 2)
      + (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 4 : ZMod 2)
      + (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 2 : ZMod 2) *
          (Audit.A4067.bit 4 i 3 : ZMod 2)
      + (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 2 : ZMod 2) *
          (Audit.A4067.bit 4 i 4 : ZMod 2)
      + (Audit.A4067.bit 4 i 1 : ZMod 2) * (Audit.A4067.bit 4 i 3 : ZMod 2) *
          (Audit.A4067.bit 4 i 4 : ZMod 2)
    let c : ℕ → ZMod q := fun g =>
      ((q / 2 : ℕ) : ZMod q) * ∑ l ∈ Finset.Icc 1 (m - 1),
          (Audit.A4067.bit m g (π' l) : ZMod q) * (Audit.A4067.bit m g (π' (l + 1)) : ZMod q)
        + ∑ l ∈ Finset.Icc 1 m, v' l * (Audit.A4067.bit m g l : ZMod q) + v' 0
    let d : ℕ → ZMod q := fun g =>
      c g + ((q / 2 : ℕ) : ZMod q) * (Audit.A4067.bit m g (π' 1) : ZMod q)
    have hcd := gdj_isZCP hq heven hm π' hπ' v' c d (fun _ => rfl) (fun _ => rfl)
    have hab := ab14_isZCP a b (fun _ => rfl) (fun _ => rfl)
    have hres := h q m hq heven hm π' hπ' v' a b c d hcd hab
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rw [isZCAP_iff] at hres
    have hπ_eq : ∀ l : Fin m, π' (l.val + 1) = (π l).val + 1 := by
      intro l
      have hk : 1 ≤ l.val + 1 ∧ l.val + 1 ≤ m := by omega
      dsimp only [π']
      rw [dif_pos hk]
      congr 2
    have hv0 : v' 0 = v₀ := by simp [v']
    have hv_eq : ∀ l : Fin m, v' (l.val + 1) = v l := by
      intro l
      have hk : 1 ≤ l.val + 1 ∧ l.val + 1 ≤ m := by omega
      dsimp only [v']
      rw [dif_pos hk]
      congr 1
    have hS_eq : (fun (i : Fin 14) (g : Fin (2 ^ m)) => Audit.A4067.xi q ^ (Audit.A4067.fT2 q m π' v' i.val g.val).val) =
        (fun (i : Fin 14) (g : Fin (2 ^ m)) =>
          Audit.A4067s8.xiRoot q ^ (Audit.A4067s8.lemma6S q m hm π v₀ v i g).val) := by
      ext i g
      rw [fT2_eq_lemma6S hm π π' hπ_eq v₀ v v' hv0 hv_eq i g]
      rfl
    have hT_eq : (fun (i : Fin 14) (g : Fin (2 ^ m)) =>
          Audit.A4067.xi q ^ (Audit.A4067.fT2 q m π' v' i.val g.val +
            ((q / 2 : ℕ) : ZMod q) * (Audit.A4067.bit m g.val (π' 1) : ZMod q)).val) =
        (fun (i : Fin 14) (g : Fin (2 ^ m)) =>
          Audit.A4067s8.xiRoot q ^ (Audit.A4067s8.lemma6T q m hm π v₀ v i g).val) := by
      ext i g
      unfold Audit.A4067s8.lemma6T Audit.A4067s8.binDigit Audit.A4067.bit
      rw [fT2_eq_lemma6S hm π π' hπ_eq v₀ v v' hv0 hv_eq i g]
      have h1 : π' 1 = (π ⟨0, hm⟩).val + 1 := hπ_eq ⟨0, hm⟩
      have hm1 : m - π' 1 = m - 1 - (π ⟨0, hm⟩).val := by omega
      rw [hm1]
      rfl
    rw [hS_eq, hT_eq] at hres
    exact hres
  · intro h q m hq heven hm π' hπ' v' _ _ _ _ _ _ _ _ _ _
    let f : Fin m → Fin m := fun l =>
      ⟨π' (l.val + 1) - 1, by
        have h1 := hπ'.1 (l.val + 1) (by omega) (by omega)
        omega⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have h1 := hπ'.1 (x.val + 1) (by omega) (by omega)
      have h2 := hπ'.1 (y.val + 1) (by omega) (by omega)
      have hval : π' (x.val + 1) - 1 = π' (y.val + 1) - 1 := congrArg Fin.val hxy
      have hidx := hπ'.2 (x.val + 1) (y.val + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact Fin.ext (by omega)
    let π : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let v : Fin m → ZMod q := fun l => v' (l.val + 1)
    have hπ_eq : ∀ l : Fin m, π' (l.val + 1) = (π l).val + 1 := by
      intro l
      have h1 := hπ'.1 (l.val + 1) (by omega) (by omega)
      change π' (l.val + 1) = (π' (l.val + 1) - 1) + 1
      omega
    have hres := h q m hq heven hm π (v' 0) v
    rw [isZCAP_iff]
    have hS_eq : (fun (i : Fin 14) (g : Fin (2 ^ m)) => Audit.A4067.xi q ^ (Audit.A4067.fT2 q m π' v' i.val g.val).val) =
        (fun (i : Fin 14) (g : Fin (2 ^ m)) =>
          Audit.A4067s8.xiRoot q ^ (Audit.A4067s8.lemma6S q m hm π (v' 0) v i g).val) := by
      ext i g
      rw [fT2_eq_lemma6S hm π π' hπ_eq (v' 0) v v' rfl (fun _ => rfl) i g]
      rfl
    have hT_eq : (fun (i : Fin 14) (g : Fin (2 ^ m)) =>
          Audit.A4067.xi q ^ (Audit.A4067.fT2 q m π' v' i.val g.val +
            ((q / 2 : ℕ) : ZMod q) * (Audit.A4067.bit m g.val (π' 1) : ZMod q)).val) =
        (fun (i : Fin 14) (g : Fin (2 ^ m)) =>
          Audit.A4067s8.xiRoot q ^ (Audit.A4067s8.lemma6T q m hm π (v' 0) v i g).val) := by
      ext i g
      unfold Audit.A4067s8.lemma6T Audit.A4067s8.binDigit Audit.A4067.bit
      rw [fT2_eq_lemma6S hm π π' hπ_eq (v' 0) v v' rfl (fun _ => rfl) i g]
      have h1 : π' 1 = (π ⟨0, hm⟩).val + 1 := hπ_eq ⟨0, hm⟩
      have hm1 : m - π' 1 = m - 1 - (π ⟨0, hm⟩).val := by omega
      rw [hm1]
      rfl
    rw [hS_eq, hT_eq]
    exact hres

end Sub.S6522
