import Mathlib
import Audit.A6751

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7605

open Finset
open scoped BigOperators
open Audit.A6751

lemma xi_ne_zero (q : ℕ) : Audit.A6751.xi q ≠ 0 := by
  unfold Audit.A6751.xi
  exact Complex.exp_ne_zero _

lemma xi_pow_q (q : ℕ) (hq : 0 < q) : Audit.A6751.xi q ^ q = 1 := by
  unfold Audit.A6751.xi
  rw [← Complex.exp_nat_mul]
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h : (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I := by
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

lemma xi_conj (q : ℕ) : (starRingEnd ℂ) (Audit.A6751.xi q) = (Audit.A6751.xi q)⁻¹ := by
  unfold Audit.A6751.xi
  have hz : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))
      = -(2 * (Real.pi : ℂ) * Complex.I / (q : ℂ)) := by
    rw [map_div₀, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast]
    ring
  calc (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ)))
      = Complex.exp ((starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))) :=
        (Complex.exp_conj _).symm
    _ = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))) := by rw [hz]
    _ = (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ)))⁻¹ := Complex.exp_neg _

lemma xi_pow_conj (q n : ℕ) :
    (starRingEnd ℂ) (Audit.A6751.xi q ^ n) = (Audit.A6751.xi q ^ n)⁻¹ := by
  rw [map_pow, xi_conj, ← inv_pow]

lemma pow_mod_eq (x : ℂ) (n : ℕ) (hx : x ^ n = 1) (k : ℕ) : x ^ (k % n) = x ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k n]
  rw [pow_add, pow_mul, hx, one_pow, mul_one]

lemma xi_pow_val_add (q : ℕ) (hq : 0 < q) (a b : ZMod q) :
    Audit.A6751.xi q ^ a.val * Audit.A6751.xi q ^ b.val = Audit.A6751.xi q ^ (a + b).val := by
  haveI : NeZero q := ⟨hq.ne'⟩
  rw [← pow_add, ← pow_mod_eq _ q (xi_pow_q q hq), ZMod.val_add]

lemma xi_val_sub (q : ℕ) (hq : 0 < q) (a b : ZMod q) :
    Audit.A6751.xi q ^ (a - b).val = Audit.A6751.xi q ^ a.val * (Audit.A6751.xi q ^ b.val)⁻¹ := by
  have h : Audit.A6751.xi q ^ (a - b).val * Audit.A6751.xi q ^ b.val = Audit.A6751.xi q ^ a.val := by
    rw [xi_pow_val_add q hq, sub_add_cancel]
  rw [← h, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (xi_ne_zero q)), mul_one]

lemma xi_conj_sub (q : ℕ) (hq : 0 < q) (a b : ZMod q) :
    (starRingEnd ℂ) (Audit.A6751.xi q ^ (a - b).val) = Audit.A6751.xi q ^ (b - a).val := by
  rw [xi_pow_conj, xi_val_sub q hq a b, xi_val_sub q hq b a, mul_inv, inv_inv]
  ring

lemma sum_range_range_reindex (f : ℕ → ℕ → ℂ) (L : ℕ) : ∑ k ∈ range L, ∑ k' ∈ range L, f k k' = ∑ τ ∈ range L, ∑ k ∈ range (L - τ), f k (k + τ) + ∑ τ ∈ range L, ∑ k' ∈ range (L - τ - 1), f (k' + τ + 1) k' := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hF : ∑ k ∈ range (L + 1), ∑ k' ∈ range (L + 1), f k k' = (∑ k ∈ range L, ∑ k' ∈ range L, f k k') + (∑ k ∈ range (L + 1), f k L) + (∑ k' ∈ range L, f L k') := by
      simp only [sum_range_succ]
      rw [sum_add_distrib]
      ring
    have hT1 : ∑ τ ∈ range (L + 1), ∑ k ∈ range (L + 1 - τ), f k (k + τ) = (∑ τ ∈ range L, ∑ k ∈ range (L - τ), f k (k + τ)) + (∑ k ∈ range (L + 1), f k L) := by
      rw [sum_range_succ]
      have hlast : ∑ k ∈ range (L + 1 - L), f k (k + L) = f 0 L := by
        rw [show L + 1 - L = 1 by omega, sum_range_one]
        rw [show 0 + L = L by omega]
      rw [hlast]
      have hsplit : ∑ τ ∈ range L, ∑ k ∈ range (L + 1 - τ), f k (k + τ) = (∑ τ ∈ range L, ∑ k ∈ range (L - τ), f k (k + τ)) + ∑ τ ∈ range L, f (L - τ) L := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro τ hτ
        have hτ' : τ < L := mem_range.mp hτ
        rw [show L + 1 - τ = (L - τ) + 1 by omega, sum_range_succ,
          show L - τ + τ = L by omega]
      rw [hsplit]
      have hrefl : ∑ τ ∈ range L, f (L - τ) L = ∑ k ∈ range L, f (k + 1) L := by
        rw [← sum_range_reflect (fun i => f (i + 1) L) L]
        apply sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        rw [show L - 1 - i + 1 = L - i by omega]
      rw [hrefl, sum_range_succ' (fun k => f k L) L]
      ring
    have hT2 : ∑ τ ∈ range (L + 1), ∑ k' ∈ range (L + 1 - τ - 1), f (k' + τ + 1) k' = (∑ τ ∈ range L, ∑ k' ∈ range (L - τ - 1), f (k' + τ + 1) k') + (∑ k' ∈ range L, f L k') := by
      rw [sum_range_succ]
      have hzero : ∑ k' ∈ range (L + 1 - L - 1), f (k' + L + 1) k' = 0 := by
        rw [show L + 1 - L - 1 = 0 by omega, sum_range_zero]
      rw [hzero, add_zero]
      have hsplit : ∑ τ ∈ range L, ∑ k' ∈ range (L + 1 - τ - 1), f (k' + τ + 1) k' = (∑ τ ∈ range L, ∑ k' ∈ range (L - τ - 1), f (k' + τ + 1) k') + ∑ τ ∈ range L, f L (L - τ - 1) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro τ hτ
        have hτ' : τ < L := mem_range.mp hτ
        rw [show L + 1 - τ - 1 = (L - τ - 1) + 1 by omega, sum_range_succ,
          show L - τ - 1 + τ + 1 = L by omega]
      rw [hsplit]
      have hrefl : ∑ τ ∈ range L, f L (L - τ - 1) = ∑ k' ∈ range L, f L k' := by
        rw [show (fun τ => f L (L - τ - 1)) = (fun τ => f L (L - 1 - τ)) by funext τ; congr 1; omega]
        exact sum_range_reflect (fun i => f L i) L
      rw [hrefl]
    rw [hF, hT1, hT2, ih]
    ring
lemma corrSet_eq_zero_of_ge {q N : ℕ} (A B : Fin N → ℕ → ZMod q) (L : ℕ) (τ : ℤ) (hτ : 0 ≤ τ) (hL : L ≤ τ.toNat) : Audit.A6751.corrSet A B L τ = 0 := by
  rw [Audit.A6751.corrSet]
  apply sum_eq_zero
  intro n _
  rw [Audit.A6751.corr, if_pos hτ, Audit.A6751.corrPos, show L - τ.toNat = 0 by omega]
  simp

theorem prove_claim_1 : Audit.A6751.claim_1 := by
  intro q M N L hq hN hL fam hfam
  obtain ⟨h0, h1, h2⟩ := hfam
  have horth : ∀ i j : Fin M, ∑ n : Fin N, (∑ k ∈ range L, Audit.A6751.xi q ^ (fam i n k).val) * (starRingEnd ℂ) (∑ k ∈ range L, Audit.A6751.xi q ^ (fam j n k).val) = if i = j then ((N * L : ℕ) : ℂ) else 0 := by
    intro i j
    have hexp : ∑ n : Fin N, (∑ k ∈ range L, Audit.A6751.xi q ^ (fam i n k).val) * (starRingEnd ℂ) (∑ k ∈ range L, Audit.A6751.xi q ^ (fam j n k).val) = ∑ n : Fin N, ∑ k ∈ range L, ∑ k' ∈ range L, Audit.A6751.xi q ^ (fam i n k - fam j n k').val := by
      apply sum_congr rfl
      intro n _
      rw [map_sum]
      rw [sum_mul]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro k' _
      rw [xi_pow_conj]
      exact (xi_val_sub q hq (fam i n k) (fam j n k')).symm
    rw [hexp]
    have hre : ∑ n : Fin N, ∑ k ∈ range L, ∑ k' ∈ range L, Audit.A6751.xi q ^ (fam i n k - fam j n k').val = ∑ τ ∈ range L, ∑ n : Fin N, ∑ k ∈ range (L - τ), Audit.A6751.xi q ^ (fam i n k - fam j n (k + τ)).val + ∑ τ ∈ range L, ∑ n : Fin N, ∑ k' ∈ range (L - τ - 1), Audit.A6751.xi q ^ (fam i n (k' + τ + 1) - fam j n k').val := by
      have hper : ∀ n : Fin N, ∑ k ∈ range L, ∑ k' ∈ range L, Audit.A6751.xi q ^ (fam i n k - fam j n k').val = (∑ τ ∈ range L, ∑ k ∈ range (L - τ), Audit.A6751.xi q ^ (fam i n k - fam j n (k + τ)).val) + ∑ τ ∈ range L, ∑ k' ∈ range (L - τ - 1), Audit.A6751.xi q ^ (fam i n (k' + τ + 1) - fam j n k').val :=
        fun n => sum_range_range_reindex (fun k k' => (Audit.A6751.xi q) ^ (fam i n k - fam j n k').val) L
      calc ∑ n : Fin N, ∑ k ∈ range L, ∑ k' ∈ range L, Audit.A6751.xi q ^ (fam i n k - fam j n k').val
          = ∑ n : Fin N, ((∑ τ ∈ range L, ∑ k ∈ range (L - τ), Audit.A6751.xi q ^ (fam i n k - fam j n (k + τ)).val) + ∑ τ ∈ range L, ∑ k' ∈ range (L - τ - 1), Audit.A6751.xi q ^ (fam i n (k' + τ + 1) - fam j n k').val) := by
            apply sum_congr rfl
            intro n _
            exact hper n
        _ = (∑ n : Fin N, ∑ τ ∈ range L, ∑ k ∈ range (L - τ), (Audit.A6751.xi q) ^ (fam i n k - fam j n (k + τ)).val) + ∑ n : Fin N, ∑ τ ∈ range L, ∑ k' ∈ range (L - τ - 1), (Audit.A6751.xi q) ^ (fam i n (k' + τ + 1) - fam j n k').val := sum_add_distrib
        _ = _ := by
            congr 1
            · exact sum_comm
            · exact sum_comm
    rw [hre]
    have hc1 : ∑ τ ∈ range L, ∑ n : Fin N, ∑ k ∈ range (L - τ), Audit.A6751.xi q ^ (fam i n k - fam j n (k + τ)).val = ∑ τ ∈ range L, corrSet (fam i) (fam j) L (τ : ℤ) := by
      apply sum_congr rfl
      intro τ hτ
      rw [corrSet]
      apply sum_congr rfl
      intro n _
      rw [corr, if_pos (by omega : (0 : ℤ) ≤ (τ : ℤ)), Int.toNat_natCast]
      rfl
    have hc2 : ∑ τ ∈ range L, ∑ n : Fin N, ∑ k' ∈ range (L - τ - 1), Audit.A6751.xi q ^ (fam i n (k' + τ + 1) - fam j n k').val = ∑ τ ∈ range L, (starRingEnd ℂ) (corrSet (fam j) (fam i) L ((τ + 1 : ℕ) : ℤ)) := by
      apply sum_congr rfl
      intro τ hτ
      rw [corrSet, map_sum]
      apply sum_congr rfl
      intro n _
      rw [corr, if_pos (by omega : (0 : ℤ) ≤ ((τ + 1 : ℕ) : ℤ)), Int.toNat_natCast]
      rw [corrPos, map_sum]
      rw [show L - ((τ + 1 : ℕ)) = L - τ - 1 by omega]
      apply sum_congr rfl
      intro k' _
      exact (xi_conj_sub q hq (fam j n k') (fam i n (k' + τ + 1))).symm
    rw [hc1, hc2]
    have hfirst : ∑ τ ∈ range L, corrSet (fam i) (fam j) L (τ : ℤ) = if i = j then ((N * L : ℕ) : ℂ) else 0 := by
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        rw [sum_eq_single 0]
        · rw [Int.natCast_zero, h0 i]
        · intro τ hτ hτ0
          exact h1 i (τ : ℤ) (by exact_mod_cast hτ0) (by rw [Int.natAbs_natCast]; exact mem_range.mp hτ)
        · intro h
          exact absurd (mem_range.mpr hL) h
      · rw [if_neg hij]
        apply sum_eq_zero
        intro τ hτ
        exact h2 i j hij (τ : ℤ) (by rw [Int.natAbs_natCast]; exact mem_range.mp hτ)
    have hsecond : ∑ τ ∈ range L, (starRingEnd ℂ) (corrSet (fam j) (fam i) L ((τ + 1 : ℕ) : ℤ)) = 0 := by
      apply sum_eq_zero
      intro τ hτ
      rw [mem_range] at hτ
      by_cases hlt : τ + 1 < L
      · by_cases hij : i = j
        · subst hij
          rw [h1 i ((τ + 1 : ℕ) : ℤ) (by omega) (by rw [Int.natAbs_natCast]; omega)]
          simp
        · rw [h2 j i (fun h => hij h.symm) ((τ + 1 : ℕ) : ℤ) (by rw [Int.natAbs_natCast]; omega)]
          simp
      · have hτL : τ = L - 1 := by omega
        subst hτL
        rw [show ((L - 1 + 1 : ℕ) : ℤ) = (L : ℤ) by omega]
        rw [corrSet_eq_zero_of_ge (fam j) (fam i) L (L : ℤ) (by omega) (by simp)]
        simp
    rw [hfirst, hsecond, add_zero]
  have hli : LinearIndependent ℂ (fun i : Fin M => fun n : Fin N => ∑ k ∈ range L, Audit.A6751.xi q ^ (fam i n k).val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hgn : ∀ n : Fin N, ∑ j ∈ Finset.univ, g j * (∑ k ∈ range L, Audit.A6751.xi q ^ (fam j n k).val) = 0 := by
      intro n
      have h := congrFun hg n
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    have hkey : ∑ n ∈ Finset.univ, (∑ j ∈ Finset.univ, g j * (∑ k ∈ range L, Audit.A6751.xi q ^ (fam j n k).val)) * (starRingEnd ℂ) (∑ k ∈ range L, Audit.A6751.xi q ^ (fam i n k).val) = g i * ((N * L : ℕ) : ℂ) := by
      calc _ = ∑ n : Fin N, ∑ j : Fin M, g j * ((∑ k ∈ range L, (Audit.A6751.xi q) ^ (fam j n k).val) * (starRingEnd ℂ) (∑ k ∈ range L, (Audit.A6751.xi q) ^ (fam i n k).val)) := by
            apply sum_congr rfl
            intro n _
            rw [sum_mul]
            apply sum_congr rfl
            intro j _
            ring
        _ = ∑ j : Fin M, ∑ n : Fin N, g j * ((∑ k ∈ range L, (Audit.A6751.xi q) ^ (fam j n k).val) * (starRingEnd ℂ) (∑ k ∈ range L, (Audit.A6751.xi q) ^ (fam i n k).val)) := sum_comm
        _ = ∑ j : Fin M, g j * ∑ n : Fin N, ((∑ k ∈ range L, (Audit.A6751.xi q) ^ (fam j n k).val) * (starRingEnd ℂ) (∑ k ∈ range L, (Audit.A6751.xi q) ^ (fam i n k).val)) := by
            apply sum_congr rfl
            intro j _
            rw [mul_sum]
        _ = ∑ j : Fin M, g j * (if j = i then ((N * L : ℕ) : ℂ) else 0) := by
            apply sum_congr rfl
            intro j _
            rw [horth j i]
        _ = g i * ((N * L : ℕ) : ℂ) := by
            rw [sum_eq_single i]
            · simp
            · intro j _ hji
              rw [if_neg hji, mul_zero]
            · intro hi
              exact absurd (mem_univ i) hi
    have hzero : ∑ n : Fin N, (∑ j : Fin M, g j * (∑ k ∈ range L, (Audit.A6751.xi q) ^ (fam j n k).val)) * (starRingEnd ℂ) (∑ k ∈ range L, (Audit.A6751.xi q) ^ (fam i n k).val) = 0 := by
      apply sum_eq_zero
      intro n _
      rw [hgn n]
      simp
    rw [hzero] at hkey
    have hNL : ((N * L : ℕ) : ℂ) ≠ 0 := by
      rw [Nat.cast_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (Nat.cast_ne_zero.mpr hL.ne')
    exact (mul_eq_zero.mp hkey.symm).resolve_right hNL
  have hle := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card] at hle
  simpa using hle
/- Counterexample to Theorem th-moscc as stated: M = 1, L1 = L2 = 1, q = 2, A = B = 0.
   The hypothesis IsCCC holds, but at shift 1 the two rows have autocorrelation 1 each, so
   the MOCSS condition fails. -/
theorem refute_claim_3 : ¬ Audit.A6751.claim_3 := by
  intro h
  have hA : Audit.A6751.IsCCC (fun a b : Fin 1 => (fun _ _ _ => (0 : ZMod 2)) a.val b.val) 1 := by
    simp [Audit.A6751.IsCCC, Audit.A6751.IsMOCSS, Audit.A6751.IsZCCS, Audit.A6751.corrSet,
      Audit.A6751.corr, Audit.A6751.corrPos]
    omega
  have hB : Audit.A6751.IsCCC (fun a b : Fin 1 => (fun _ _ _ => (0 : ZMod 2)) a.val b.val) 1 := hA
  have hM := h 2 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ => (0 : ZMod 2)) (fun _ _ _ => (0 : ZMod 2)) hA hB
  have h1 := hM.2.1 0 (1 : ℤ) (by decide) (by decide)
  have hc : Audit.A6751.corrSet
      (fun idx : Fin (2 * 1) => Audit.A6751.mosccSeq (fun _ _ _ => (0 : ZMod 2))
        (fun _ _ _ => (0 : ZMod 2)) 1 1 (0 : Fin 1).val idx.val)
      (fun idx : Fin (2 * 1) => Audit.A6751.mosccSeq (fun _ _ _ => (0 : ZMod 2))
        (fun _ _ _ => (0 : ZMod 2)) 1 1 (0 : Fin 1).val idx.val) (1 + 1) 1 = 2 := by
    simp [Audit.A6751.corrSet, Audit.A6751.corr, Audit.A6751.corrPos,
      Audit.A6751.mosccSeq, Audit.A6751.concatSeq]
  rw [hc] at h1
  norm_num at h1

end Sub.S7605
