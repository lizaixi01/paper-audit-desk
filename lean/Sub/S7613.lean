import Mathlib
import Audit.A6751

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7613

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


open Finset
open scoped BigOperators

lemma xi5_pow : Audit.A6751.xi 5 ^ 5 = 1 := xi_pow_q 5 (by norm_num)

lemma xi5_ne_one : Audit.A6751.xi 5 ≠ 1 := by
  intro h
  rw [Audit.A6751.xi, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hp) Complex.I_ne_zero
  have hn1 : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = 1 / 5 * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [← hn]
    field_simp
    norm_num
  have hn2 : (n : ℂ) = 1 / 5 := mul_right_cancel₀ hpi hn1
  have h5 : ((5 * n : ℤ) : ℂ) = 1 := by
    push_cast
    rw [hn2]
    norm_num
  have h5z : 5 * n = 1 := by exact_mod_cast h5
  omega

lemma geom_sum_5 (ξ : ℂ) (hξ : ξ ^ 5 = 1) (hξ1 : ξ ≠ 1) : ∑ r ∈ range 5, ξ ^ r = 0 := by
  have h := geom_sum_mul ξ 5
  rw [hξ, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hξ1)

def rowVal (n i : ℕ) : ℕ := (Audit.A6751.listedRows.getD n []).getD i 0

def cnt (s r : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin 5)).product (Finset.range (25 - s))).filter
    (fun x : Fin 5 × ℕ => ((rowVal x.1.val x.2 : ZMod 5) - (rowVal x.1.val (x.2 + s) : ZMod 5)).val % 5 = r)).card

lemma sum_pow_eq_sum_count {ι : Type} (s : Finset ι) (e : ι → ℕ) :
    ∑ i ∈ s, Audit.A6751.xi 5 ^ e i
      = ∑ r ∈ range 5, ((s.filter (fun i => e i % 5 = r)).card : ℂ) * Audit.A6751.xi 5 ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hstep : ∑ r ∈ range 5, ((insert a s).filter (fun i => e i % 5 = r)).card * Audit.A6751.xi 5 ^ r
        = (∑ r ∈ range 5, (s.filter (fun i => e i % 5 = r)).card * Audit.A6751.xi 5 ^ r)
          + Audit.A6751.xi 5 ^ (e a) := by
      have hxi : Audit.A6751.xi 5 ^ (e a) = ∑ r ∈ range 5, (if e a % 5 = r then (1 : ℂ) else 0) * Audit.A6751.xi 5 ^ r := by
        rw [← pow_mod_eq (Audit.A6751.xi 5) 5 xi5_pow (e a)]
        symm
        rw [sum_eq_single (e a % 5)]
        · simp
        · intro b hb hbne
          rw [if_neg (Ne.symm hbne), zero_mul]
        · intro h
          exact absurd (mem_range.mpr (Nat.mod_lt _ (by norm_num))) h
      rw [hxi, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      rw [mem_range] at hr
      have hcard : ((insert a s).filter (fun i => e i % 5 = r)).card
          = (s.filter (fun i => e i % 5 = r)).card + (if e a % 5 = r then 1 else 0) := by
        rw [filter_insert]
        by_cases h : e a % 5 = r
        · rw [if_pos h, if_pos h, card_insert_of_notMem]
          rw [mem_filter]
          intro hh
          exact ha hh.1
        · rw [if_neg h, if_neg h, add_zero]
      rw [hcard]
      push_cast
      ring
    rw [sum_insert ha, ih, hstep]
    ring

lemma corrSet_eq_counts (s : ℕ) :
    Audit.A6751.corrSet (fun n : Fin 5 => Audit.A6751.listedSeq n.val)
      (fun n : Fin 5 => Audit.A6751.listedSeq n.val) 25 (s : ℤ)
    = ∑ r ∈ range 5, ((cnt s r : ℕ) : ℂ) * Audit.A6751.xi 5 ^ r := by
  rw [Audit.A6751.corrSet]
  have hterm : ∀ n : Fin 5, Audit.A6751.corr (Audit.A6751.listedSeq n.val)
      (Audit.A6751.listedSeq n.val) 25 (s : ℤ)
      = ∑ i ∈ range (25 - s), Audit.A6751.xi 5 ^ (((rowVal n.val i : ZMod 5) - (rowVal n.val (i + s) : ZMod 5)).val) := by
    intro n
    rw [Audit.A6751.corr, if_pos (by omega : (0 : ℤ) ≤ (s : ℤ)), Int.toNat_natCast, Audit.A6751.corrPos]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
  rw [Finset.sum_congr rfl (fun n _ => hterm n)]
  rw [← Finset.sum_product (s := Finset.univ) (t := range (25 - s))
    (f := fun x : Fin 5 × ℕ => Audit.A6751.xi 5 ^ (((rowVal x.1.val x.2 : ZMod 5) - (rowVal x.1.val (x.2 + s) : ZMod 5)).val))]
  rw [sum_pow_eq_sum_count]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
lemma cnt_uniform (s : ℕ) (h : (List.range 5).all (fun r => cnt s r == 25 - s) = true) :
    Audit.A6751.corrSet (fun n : Fin 5 => Audit.A6751.listedSeq n.val)
      (fun n : Fin 5 => Audit.A6751.listedSeq n.val) 25 (s : ℤ) = 0 := by
  rw [corrSet_eq_counts]
  have hall : ∀ r ∈ List.range 5, cnt s r = 25 - s := by
    have h' := List.all_eq_true.mp h
    intro r hr
    have h2 := h' r hr
    simpa using h2
  rw [Finset.sum_congr rfl (fun r hr => by
    rw [show cnt s r = 25 - s from hall r (List.mem_range.mpr (Finset.mem_range.mp hr))])]
  rw [← Finset.mul_sum, geom_sum_5 _ xi5_pow xi5_ne_one, mul_zero]

lemma corr_self_neg (a : ℕ → ZMod 5) (L s : ℕ) (hs : 1 ≤ s) :
    Audit.A6751.corr a a L (-(s : ℤ)) = (starRingEnd ℂ) (Audit.A6751.corr a a L (s : ℤ)) := by
  have hneg : ¬ ((0 : ℤ) ≤ -(s : ℤ)) := by omega
  rw [Audit.A6751.corr, Audit.A6751.corr, if_neg hneg, if_pos (by omega : (0 : ℤ) ≤ (s : ℤ))]
  rw [show -(-(s : ℤ)) = (s : ℤ) by ring, Int.toNat_natCast]
  rw [Audit.A6751.corrPos, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (xi_conj_sub 5 (by norm_num) (a i) (a (i + s))).symm

lemma corrSet_self_neg (s : ℕ) (hs : 1 ≤ s) :
    Audit.A6751.corrSet (fun n : Fin 5 => Audit.A6751.listedSeq n.val)
      (fun n : Fin 5 => Audit.A6751.listedSeq n.val) 25 (-(s : ℤ))
    = (starRingEnd ℂ) (Audit.A6751.corrSet (fun n : Fin 5 => Audit.A6751.listedSeq n.val)
      (fun n : Fin 5 => Audit.A6751.listedSeq n.val) 25 (s : ℤ)) := by
  rw [Audit.A6751.corrSet, Audit.A6751.corrSet, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  exact corr_self_neg (Audit.A6751.listedSeq n.val) 25 s hs
theorem prove_claim_5 : Audit.A6751.claim_5 := by
  intro τ hτ
  have hpos : ∀ s : ℕ, s < 25 → s ≠ 0 → Audit.A6751.corrSet (fun n : Fin 5 => Audit.A6751.listedSeq n.val)
      (fun n : Fin 5 => Audit.A6751.listedSeq n.val) 25 (s : ℤ) = 0 := by
    intro s hs hs0
    have hs1 : 1 ≤ s := by omega
    interval_cases s <;> exact cnt_uniform _ (by decide)
  have hbig : ∀ s : ℕ, 25 ≤ s → Audit.A6751.corrSet (fun n : Fin 5 => Audit.A6751.listedSeq n.val)
      (fun n : Fin 5 => Audit.A6751.listedSeq n.val) 25 (s : ℤ) = 0 := by
    intro s hs
    exact corrSet_eq_zero_of_ge _ _ 25 (s : ℤ) (by omega) (by simpa using hs)
  rcases lt_or_ge τ 0 with hlt | hge
  · have h2 : 1 ≤ τ.natAbs := by omega
    have hτ' : τ = -((τ.natAbs : ℕ) : ℤ) := by
      rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hlt)]
      ring
    rw [hτ', corrSet_self_neg _ h2]
    by_cases hsmall : τ.natAbs < 25
    · rw [hpos _ hsmall (by omega)]
      simp
    · push_neg at hsmall
      rw [hbig _ hsmall]
      simp
  · have h0 : τ ≠ 0 := hτ
    have h1 : ((τ.toNat : ℕ) : ℤ) = τ := Int.toNat_of_nonneg hge
    rw [← h1]
    by_cases hsmall : τ.toNat < 25
    · exact hpos _ hsmall (by omega)
    · push_neg at hsmall
      exact hbig _ hsmall

end Sub.S7613
