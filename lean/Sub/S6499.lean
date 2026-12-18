import Mathlib
import Audit.A2371

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6499

/-
  Proof of Audit.A2371.claim_1 (arXiv:1012.3141, Z.-W. Sun):
  For odd prime p and d < p with d ≡ (p + 1)/2 (mod 2),
  sum_{k=0}^{p-1} C(2k,k)^2 * C(2k,k+d) * 64^(p-1-k) ≡ 0 (mod p^2).
-/

lemma vandermonde_choose_sq (n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (n.choose j) ^ 2 * (n - j).choose (k - j) =
      (n + k).choose (2 * k) * (2 * k).choose k := by
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (n.choose j) ^ 2 * (n - j).choose (k - j) = n.choose k * (n.choose j * k.choose (k - j)) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul : n.choose j * (n - j).choose (k - j) = n.choose k * k.choose j :=
      (Nat.choose_mul hjk).symm
    rw [sq, mul_assoc, hmul, Nat.choose_symm hjk]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hvand : ∑ j ∈ Finset.range (k + 1), n.choose j * k.choose (k - j) = (n + k).choose k := by
    rw [Nat.add_choose_eq]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => n.choose a * k.choose b) k]
  rw [hvand]
  have hcm := Nat.choose_mul (n := n + k) (k := 2 * k) (s := k) (by omega)
  have hsub : n + k - k = n := by omega
  have hsub2 : 2 * k - k = k := by omega
  rw [hsub, hsub2] at hcm
  linarith

lemma legendre_poly_identity (n : ℕ) :
    (-1 : Polynomial ℤ) ^ n *
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose j ^ 2 : ℕ) : Polynomial ℤ) * (Polynomial.X + 1) ^ (2 * j) *
          (Polynomial.X - 1) ^ (2 * (n - j)) =
    ∑ k ∈ Finset.range (n + 1),
      (-1 : Polynomial ℤ) ^ k *
        (((n + k).choose (2 * k) * (2 * k).choose k : ℕ) : Polynomial ℤ) *
        (Polynomial.X + 1) ^ (2 * k) * (4 * Polynomial.X) ^ (n - k) := by
  have hsq : (Polynomial.X - 1 : Polynomial ℤ) ^ 2 = (Polynomial.X + 1) ^ 2 + (-(4 * Polynomial.X)) := by
    ring
  have hexpand : ∀ j ∈ Finset.range (n + 1),
      (-1 : Polynomial ℤ) ^ n *
        (((n.choose j ^ 2 : ℕ) : Polynomial ℤ) * (Polynomial.X + 1) ^ (2 * j) *
          (Polynomial.X - 1) ^ (2 * (n - j))) =
      ∑ k ∈ Finset.range (n + 1),
        if j ≤ k then
          (-1 : Polynomial ℤ) ^ k *
            (((n.choose j ^ 2 * (n - j).choose (k - j) : ℕ) : Polynomial ℤ)) *
            (Polynomial.X + 1) ^ (2 * k) * (4 * Polynomial.X) ^ (n - k)
        else 0 := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (Polynomial.X - 1 : Polynomial ℤ) ^ (2 * (n - j)) =
        ∑ t ∈ Finset.range (n - j + 1),
          ((Polynomial.X + 1) ^ 2) ^ t * (-(4 * Polynomial.X)) ^ (n - j - t) *
            (((n - j).choose t : ℕ) : Polynomial ℤ) := by
      rw [pow_mul, hsq, add_pow]
    rw [hpow, Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_filter]
    have hbij : ∑ t ∈ Finset.range (n - j + 1),
          (-1 : Polynomial ℤ) ^ n *
            (((n.choose j ^ 2 : ℕ) : Polynomial ℤ) * (Polynomial.X + 1) ^ (2 * j) *
              (((Polynomial.X + 1) ^ 2) ^ t * (-(4 * Polynomial.X)) ^ (n - j - t) *
                (((n - j).choose t : ℕ) : Polynomial ℤ))) =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k => j ≤ k),
          (-1 : Polynomial ℤ) ^ k *
            (((n.choose j ^ 2 * (n - j).choose (k - j) : ℕ) : Polynomial ℤ)) *
            (Polynomial.X + 1) ^ (2 * k) * (4 * Polynomial.X) ^ (n - k) := by
      refine Finset.sum_bij (fun t _ => j + t) ?_ ?_ ?_ ?_
      · intro t ht
        have htl : t ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      · intro t₁ _ t₂ _ h; omega
      · intro k hk
        have ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk1)
        exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro t ht
        have htl : t ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hsub1 : j + t - j = t := Nat.add_sub_cancel_left j t
        have hsub2 : n - (j + t) = n - j - t := (Nat.sub_sub n j t).symm
        rw [hsub1, hsub2, neg_eq_neg_one_mul (4 * Polynomial.X : Polynomial ℤ), mul_pow, ← pow_mul, Nat.cast_mul]
        have hsign : (-1 : Polynomial ℤ) ^ n * (-1 : Polynomial ℤ) ^ (n - j - t) =
            (-1 : Polynomial ℤ) ^ (j + t) := by
          rw [← pow_add]
          have heq : n + (n - j - t) = 2 * (n - j - t) + (j + t) := by omega
          rw [heq, pow_add, pow_mul, show (-1 : Polynomial ℤ) ^ 2 = 1 by ring, one_pow, one_mul]
        have hpowX : (Polynomial.X + 1 : Polynomial ℤ) ^ (2 * j) *
            (Polynomial.X + 1 : Polynomial ℤ) ^ (2 * t) =
            (Polynomial.X + 1 : Polynomial ℤ) ^ (2 * (j + t)) := by
          rw [← pow_add]; congr 1; omega
        calc (-1 : Polynomial ℤ) ^ n *
              (((n.choose j ^ 2 : ℕ) : Polynomial ℤ) * (Polynomial.X + 1) ^ (2 * j) *
                ((Polynomial.X + 1) ^ (2 * t) * ((-1) ^ (n - j - t) * (4 * Polynomial.X) ^ (n - j - t)) *
                  (((n - j).choose t : ℕ) : Polynomial ℤ)))
            = ((-1 : Polynomial ℤ) ^ n * (-1) ^ (n - j - t)) *
              (((n.choose j ^ 2 : ℕ) : Polynomial ℤ) * (((n - j).choose t : ℕ) : Polynomial ℤ)) *
              ((Polynomial.X + 1) ^ (2 * j) * (Polynomial.X + 1) ^ (2 * t)) *
              (4 * Polynomial.X) ^ (n - j - t) := by ring
          _ = (-1 : Polynomial ℤ) ^ (j + t) *
              (((n.choose j ^ 2 : ℕ) : Polynomial ℤ) * (((n - j).choose t : ℕ) : Polynomial ℤ)) *
              (Polynomial.X + 1) ^ (2 * (j + t)) *
              (4 * Polynomial.X) ^ (n - j - t) := by rw [hsign, hpowX]
    exact hbij
  rw [Finset.mul_sum, Finset.sum_congr rfl hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.sum_filter]
  have hflt : (Finset.range (n + 1)).filter (fun j => j ≤ k) = Finset.range (k + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hflt]
  have hpull : ∑ j ∈ Finset.range (k + 1),
        (-1 : Polynomial ℤ) ^ k *
          (((n.choose j ^ 2 * (n - j).choose (k - j) : ℕ) : Polynomial ℤ)) *
          (Polynomial.X + 1) ^ (2 * k) * (4 * Polynomial.X) ^ (n - k) =
      (-1 : Polynomial ℤ) ^ k *
        (((∑ j ∈ Finset.range (k + 1), n.choose j ^ 2 * (n - j).choose (k - j) : ℕ) : Polynomial ℤ)) *
        (Polynomial.X + 1) ^ (2 * k) * (4 * Polynomial.X) ^ (n - k) := by
    rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  rw [hpull, vandermonde_choose_sq]

lemma coeff_comp_neg_X (P : Polynomial ℤ) (m : ℕ) :
    (P.comp (-Polynomial.X)).coeff m = (-1 : ℤ) ^ m * P.coeff m := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial k a =>
    rw [Polynomial.monomial_comp, neg_eq_neg_one_mul (Polynomial.X : Polynomial ℤ), mul_pow,
      show (-1 : Polynomial ℤ) ^ k = Polynomial.C ((-1 : ℤ) ^ k) by simp,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : k = m
    · subst h; simp [mul_comm]
    · simp [h]

lemma legendre_sum_odd_eq_zero (n d : ℕ) (hodd : Odd (n + d)) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * (((n + k).choose (2 * k) * (2 * k).choose k *
        (2 * k).choose (k + d) * 4 ^ (n - k) : ℕ) : ℤ) = 0 := by
  let L : Polynomial ℤ := (-1 : Polynomial ℤ) ^ n *
    ∑ j ∈ Finset.range (n + 1),
      ((n.choose j ^ 2 : ℕ) : Polynomial ℤ) * (Polynomial.X + 1) ^ (2 * j) *
        (Polynomial.X - 1) ^ (2 * (n - j))
  let R : Polynomial ℤ := ∑ k ∈ Finset.range (n + 1),
    (-1 : Polynomial ℤ) ^ k *
      (((n + k).choose (2 * k) * (2 * k).choose k : ℕ) : Polynomial ℤ) *
      (Polynomial.X + 1) ^ (2 * k) * (4 * Polynomial.X) ^ (n - k)
  have hLR : L = R := legendre_poly_identity n
  have heven : L.comp (-Polynomial.X) = L := by
    dsimp only [L]
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.neg_comp, Polynomial.one_comp,
      Polynomial.sum_comp]
    congr 1
    rw [← Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp,
      Polynomial.add_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
      Polynomial.natCast_comp]
    have h1 : (-Polynomial.X + 1 : Polynomial ℤ) ^ (2 * (n - j)) =
        (Polynomial.X - 1 : Polynomial ℤ) ^ (2 * (n - j)) := by
      have : (-Polynomial.X + 1 : Polynomial ℤ) = -(Polynomial.X - 1) := by ring
      rw [this, pow_mul, neg_sq, ← pow_mul]
    have h2 : (-Polynomial.X - 1 : Polynomial ℤ) ^ (2 * (n - (n - j))) =
        (Polynomial.X + 1 : Polynomial ℤ) ^ (2 * j) := by
      have hsub : n - (n - j) = j := Nat.sub_sub_self hjn
      have : (-Polynomial.X - 1 : Polynomial ℤ) = -(Polynomial.X + 1) := by ring
      rw [hsub, this, pow_mul, neg_sq, ← pow_mul]
    rw [h1, h2, Nat.choose_symm hjn]; ring
  have hL0 : L.coeff (n + d) = 0 := by
    have hc := congrArg (fun P => P.coeff (n + d)) heven
    rw [coeff_comp_neg_X, hodd.neg_one_pow] at hc
    omega
  have hR_coeff : R.coeff (n + d) = ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * (((n + k).choose (2 * k) * (2 * k).choose k *
        (2 * k).choose (k + d) * 4 ^ (n - k) : ℕ) : ℤ) := by
    have hsum_coeff : R.coeff (n + d) = ∑ k ∈ Finset.range (n + 1),
        ((-1 : Polynomial ℤ) ^ k *
          (((n + k).choose (2 * k) * (2 * k).choose k : ℕ) : Polynomial ℤ) *
          (Polynomial.X + 1) ^ (2 * k) * (4 * Polynomial.X) ^ (n - k)).coeff (n + d) := by
      change Polynomial.lcoeff ℤ (n + d) R = _
      dsimp only [R]
      rw [map_sum]
      rfl
    rw [hsum_coeff]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hrew : (-1 : Polynomial ℤ) ^ k *
          (((n + k).choose (2 * k) * (2 * k).choose k : ℕ) : Polynomial ℤ) *
          (Polynomial.X + 1) ^ (2 * k) * (4 * Polynomial.X) ^ (n - k) =
        Polynomial.C ((-1 : ℤ) ^ k * (((n + k).choose (2 * k) * (2 * k).choose k * 4 ^ (n - k) : ℕ) : ℤ)) *
          ((Polynomial.X + 1) ^ (2 * k) * Polynomial.X ^ (n - k)) := by
      rw [mul_pow, show (4 : Polynomial ℤ) = Polynomial.C 4 by simp, ← map_pow,
        show (-1 : Polynomial ℤ) ^ k = Polynomial.C ((-1 : ℤ) ^ k) by simp,
        show (((n + k).choose (2 * k) * (2 * k).choose k : ℕ) : Polynomial ℤ) =
          Polynomial.C (((n + k).choose (2 * k) * (2 * k).choose k : ℕ) : ℤ) by simp]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow]
      ring
    rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
    have hle : n - k ≤ n + d := by omega
    rw [if_pos hle, show n + d - (n - k) = k + d by omega]
    have hbin : ((Polynomial.X + 1 : Polynomial ℤ) ^ (2 * k)).coeff (k + d) =
        (((2 * k).choose (k + d) : ℕ) : ℤ) := by
      rw [add_comm, Polynomial.coeff_one_add_X_pow]
    rw [hbin]; push_cast; ring
  rw [← hR_coeff, ← hLR, hL0]

lemma central_binom_rec (k : ℕ) :
    (2 * (k + 1)).factorial * (2 * (k + 1)).choose (k + 1) =
      4 * (2 * k + 1) ^ 2 * ((2 * k).factorial * (2 * k).choose k) := by
  have h1 : (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
    have h2 : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose k := by
      have h := Nat.add_one_mul_choose_eq (2 * k + 1) k
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at h
      apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
      linarith
    have h3 : (2 * k + 1).choose k * (k + 1) = (2 * k + 1) * (2 * k).choose k := by
      have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        rwa [show 2 * k + 1 - k = k + 1 by omega] at this
      have := Nat.choose_succ_right_eq (2 * k) k
      have hsub : 2 * k - k = k := by omega
      rw [hsub] at this
      have hsum : (2 * k + 1).choose (k + 1) = (2 * k).choose k + (2 * k).choose (k + 1) :=
        Nat.choose_succ_succ (2 * k) k
      nlinarith [this, hsum, hsymm]
    rw [h2]; linarith [h3]
  have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [hfac]
  calc (2 * k + 2) * (2 * k + 1) * (2 * k).factorial * (2 * (k + 1)).choose (k + 1)
      = 2 * (2 * k + 1) * (2 * k).factorial * ((2 * (k + 1)).choose (k + 1) * (k + 1)) := by ring
    _ = 2 * (2 * k + 1) * (2 * k).factorial * (2 * (2 * k + 1) * (2 * k).choose k) := by rw [h1]
    _ = 4 * (2 * k + 1) ^ 2 * ((2 * k).factorial * (2 * k).choose k) := by ring

lemma central_binom_congr_mod_sq {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∀ k : ℕ, k ≤ (p - 1) / 2 →
      (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) =
        (-1 : ZMod (p ^ 2)) ^ k * (16 : ZMod (p ^ 2)) ^ k *
          ((((p - 1) / 2 + k).choose (2 * k) : ℕ) : ZMod (p ^ 2)) := by
  set n := (p - 1) / 2
  have hp_eq : 2 * n + 1 = p := by
    rcases hodd with ⟨m, rfl⟩
    dsimp only [n]; omega
  -- First prove multiplied by (2k)! by induction on k
  have hmul : ∀ k : ℕ, k ≤ n →
      (((2 * k).factorial * (2 * k).choose k : ℕ) : ZMod (p ^ 2)) =
        (-1 : ZMod (p ^ 2)) ^ k * (16 : ZMod (p ^ 2)) ^ k *
          (((2 * k).factorial * (n + k).choose (2 * k) : ℕ) : ZMod (p ^ 2)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hstep_r : (2 * (k + 1)).factorial * (n + (k + 1)).choose (2 * (k + 1)) =
          (n + k + 1) * (n - k) * ((2 * k).factorial * (n + k).choose (2 * k)) := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose (n + k + 1) (2 * k + 2)
        have h2 := Nat.descFactorial_eq_factorial_mul_choose (n + k) (2 * k)
        have h3 : (n + k + 1).descFactorial (2 * k + 2) =
            (n + k + 1) * (n - k) * (n + k).descFactorial (2 * k) := by
          rw [Nat.descFactorial_succ, show n + k + 1 - (2 * k + 1) = n - k by omega,
            Nat.succ_descFactorial_succ]
          ring
        have h4 : n + (k + 1) = n + k + 1 := by omega
        have h5 : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [h4, h5, ← h1, h3, h2]
      have hmod : ((4 * ((n + k + 1) * (n - k)) + (2 * k + 1) ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := by
        have hnat : 4 * ((n + k + 1) * (n - k)) + (2 * k + 1) ^ 2 = p ^ 2 := by
          have hz : (4 : ℤ) * (((n : ℤ) + (k : ℤ) + 1) * ((n : ℤ) - (k : ℤ))) +
              (2 * (k : ℤ) + 1) ^ 2 = (p : ℤ) ^ 2 := by
            have hpz : 2 * (n : ℤ) + 1 = (p : ℤ) := by exact_mod_cast hp_eq
            nlinarith
          have hkn : k ≤ n := by omega
          have hcast : ((4 * ((n + k + 1) * (n - k)) + (2 * k + 1) ^ 2 : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) := by
            push_cast [Nat.cast_sub hkn]; linarith
          exact_mod_cast hcast
        rw [hnat, ZMod.natCast_self]
      push_cast at hmod
      rw [central_binom_rec, hstep_r]
      push_cast
      push_cast at ih'
      rw [ih', eq_neg_of_add_eq_zero_right hmod, pow_succ (-1 : ZMod (p ^ 2)) k,
        pow_succ (16 : ZMod (p ^ 2)) k]
      ring
  intro k hk
  have hcop : Nat.Coprime (2 * k).factorial (p ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    exact (hp.coprime_iff_not_dvd.mpr (hp.dvd_factorial.not.mpr (by omega))).symm
  have hunit : IsUnit (((2 * k).factorial : ℕ) : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime (2 * k).factorial (p ^ 2)).mpr hcop
  have heq := hmul k hk
  push_cast at heq
  have heq' : (((2 * k).factorial : ℕ) : ZMod (p ^ 2)) * (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) =
      (((2 * k).factorial : ℕ) : ZMod (p ^ 2)) *
        ((-1 : ZMod (p ^ 2)) ^ k * (16 : ZMod (p ^ 2)) ^ k *
          (((n + k).choose (2 * k) : ℕ) : ZMod (p ^ 2))) := by
    rw [heq]; ring
  exact hunit.mul_left_cancel heq'

lemma list_range_map_sum (f : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]

theorem solution : Audit.A2371.claim_1 := by
  intro p hp hodd d hd_lt hpar
  set n := (p - 1) / 2
  have hp_eq : 2 * n + 1 = p := by
    rcases hodd with ⟨m, rfl⟩
    dsimp only [n]; omega
  suffices hzero : (Audit.A2371.clearedBinomialSum p d : ZMod (p ^ 2)) = 0 by
    have hdvd : p ^ 2 ∣ Audit.A2371.clearedBinomialSum p d :=
      (ZMod.natCast_eq_zero_iff _ _).mp hzero
    exact Nat.mod_eq_zero_of_dvd hdvd
  unfold Audit.A2371.clearedBinomialSum
  rw [list_range_map_sum]
  push_cast
  rw [show Finset.range p = Finset.range ((n + 1) + (p - (n + 1))) by congr 1; omega,
    Finset.sum_range_add]
  have hhigh : ∑ x ∈ Finset.range (p - (n + 1)),
      ((((2 * (n + 1 + x)).choose (n + 1 + x) : ℕ) : ZMod (p ^ 2)) ^ 2 *
        (((2 * (n + 1 + x)).choose (n + 1 + x + d) : ℕ) : ZMod (p ^ 2)) *
        (64 : ZMod (p ^ 2)) ^ (p - 1 - (n + 1 + x))) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx_lt : n + 1 + x < p := by
      have := Finset.mem_range.mp hx; omega
    set k := n + 1 + x
    have hp_dvd : p ∣ (2 * k).choose k := by
      have hfac := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      rw [show 2 * k - k = k by omega] at hfac
      have hdvd_all : p ∣ (2 * k).choose k * k.factorial * k.factorial := by
        rw [hfac]; exact Nat.dvd_factorial hp.pos (by omega)
      have hnot : ¬ (p ∣ k.factorial) := hp.dvd_factorial.not.mpr (by omega)
      have h1 := (hp.dvd_mul.mp hdvd_all).resolve_right hnot
      exact (hp.dvd_mul.mp h1).resolve_right hnot
    have hp2_dvd : p ^ 2 ∣ (2 * k).choose k ^ 2 := pow_dvd_pow_of_dvd hp_dvd 2
    have h0 : (((2 * k).choose k ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hp2_dvd
    rw [← Nat.cast_pow, h0, zero_mul, zero_mul]
  rw [hhigh, add_zero]
  have hlow : ∑ k ∈ Finset.range (n + 1),
      ((((2 * k).choose k : ℕ) : ZMod (p ^ 2)) ^ 2 *
        (((2 * k).choose (k + d) : ℕ) : ZMod (p ^ 2)) *
        (64 : ZMod (p ^ 2)) ^ (p - 1 - k)) =
      (64 : ZMod (p ^ 2)) ^ (p - 1 - n) * (16 : ZMod (p ^ 2)) ^ n *
        ((∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ k * (((n + k).choose (2 * k) * (2 * k).choose k *
            (2 * k).choose (k + d) * 4 ^ (n - k) : ℕ) : ℤ) : ℤ) : ZMod (p ^ 2)) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcb : (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) ^ 2 =
        ((-1 : ZMod (p ^ 2)) ^ k * (16 : ZMod (p ^ 2)) ^ k *
          (((n + k).choose (2 * k) : ℕ) : ZMod (p ^ 2))) *
          (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) := by
      calc (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) ^ 2
          = (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) * (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) :=
            sq _
        _ = ((-1 : ZMod (p ^ 2)) ^ k * (16 : ZMod (p ^ 2)) ^ k *
              (((n + k).choose (2 * k) : ℕ) : ZMod (p ^ 2))) *
              (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) := by
            congr 1
            exact central_binom_congr_mod_sq hp hodd k hkn
    rw [hcb]
    have hpow64 : (64 : ZMod (p ^ 2)) ^ (p - 1 - k) =
        (64 : ZMod (p ^ 2)) ^ (p - 1 - n) * (64 : ZMod (p ^ 2)) ^ (n - k) := by
      rw [← pow_add]; congr 1; omega
    have hpow16 : (16 : ZMod (p ^ 2)) ^ k * (64 : ZMod (p ^ 2)) ^ (n - k) =
        (16 : ZMod (p ^ 2)) ^ n * (4 : ZMod (p ^ 2)) ^ (n - k) := by
      rw [show (64 : ZMod (p ^ 2)) = 16 * 4 by norm_num, mul_pow, ← mul_assoc, ← pow_add,
        show k + (n - k) = n by omega]
    rw [hpow64]
    push_cast
    calc ((-1 : ZMod (p ^ 2)) ^ k * 16 ^ k * (((n + k).choose (2 * k) : ℕ) : ZMod (p ^ 2))) *
          (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) *
          (((2 * k).choose (k + d) : ℕ) : ZMod (p ^ 2)) *
          (64 ^ (p - 1 - n) * 64 ^ (n - k))
        = 64 ^ (p - 1 - n) * (16 ^ k * 64 ^ (n - k)) *
          ((-1) ^ k * (((n + k).choose (2 * k) : ℕ) : ZMod (p ^ 2)) *
            (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) * (((2 * k).choose (k + d) : ℕ) : ZMod (p ^ 2))) := by ring
      _ = 64 ^ (p - 1 - n) * (16 ^ n * 4 ^ (n - k)) *
          ((-1) ^ k * (((n + k).choose (2 * k) : ℕ) : ZMod (p ^ 2)) *
            (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) * (((2 * k).choose (k + d) : ℕ) : ZMod (p ^ 2))) := by
          rw [hpow16]
      _ = 64 ^ (p - 1 - n) * 16 ^ n *
          ((-1) ^ k * ((((n + k).choose (2 * k) : ℕ) : ZMod (p ^ 2)) *
            (((2 * k).choose k : ℕ) : ZMod (p ^ 2)) * (((2 * k).choose (k + d) : ℕ) : ZMod (p ^ 2)) *
            4 ^ (n - k))) := by ring
  rw [hlow]
  have hodd_nd : Odd (n + d) := by
    have hpar' : d % 2 = (n + 1) % 2 := by
      have : (p + 1) / 2 = n + 1 := by omega
      rwa [this] at hpar
    exact Nat.odd_iff.mpr (by omega)
  rw [legendre_sum_odd_eq_zero n d hodd_nd, Int.cast_zero, mul_zero]

end Sub.S6499
