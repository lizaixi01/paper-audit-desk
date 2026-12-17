import Mathlib
import Audit.A2920
import Audit.A2920s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2920s15

private def representationsByHead {B : Type} (w : B → ℕ) (a n : ℕ) (ha : 0 < a) :
    {t : ℕ × B // a * t.1 + w t.2 = n} ≃
      (Σ i : Fin (n / a + 1), {t : B // w t = n - a * (i : ℕ)}) where
  toFun := fun ⟨⟨i,t⟩,ht⟩ => by
    have hle : a * i ≤ n := by
      rw [← ht]
      exact Nat.le_add_right _ _
    have hdiv : i ≤ n / a := (Nat.le_div_iff_mul_le ha).mpr (by
      rw [Nat.mul_comm]
      exact hle)
    refine ⟨⟨i, Nat.lt_succ_of_le hdiv⟩, ⟨t, ?_⟩⟩
    change w t = n - a * i
    rw [← ht, Nat.add_sub_cancel_left]
  invFun t := by
    have hle : a * (t.1 : ℕ) ≤ n := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le ha).mp (Nat.le_of_lt_succ t.1.isLt)
    refine ⟨((t.1 : ℕ), t.2.1), ?_⟩
    rw [t.2.2, Nat.add_sub_of_le hle]
  left_inv := by
    rintro ⟨⟨i,t⟩,h⟩
    rfl
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨t,ht⟩⟩
    rfl

private def singleRepresentations (a n : ℕ) (ha : 0 < a) :
    {x : ℕ // a * x = n} ≃
      ↑((Finset.range (n / a + 1)).filter (fun x => n - a * x = 0)) where
  toFun x := by
    have hdiv : x.1 ≤ n / a := (Nat.le_div_iff_mul_le ha).mpr (by
      rw [Nat.mul_comm, x.2])
    refine ⟨x.1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv),?_⟩⟩
    rw [x.2, Nat.sub_self]
  invFun x := by
    have hx := Finset.mem_filter.mp x.2
    have hle : a * x.1 ≤ n := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le ha).mp (Nat.le_of_lt_succ (Finset.mem_range.mp hx.1))
    exact ⟨x.1, Nat.le_antisymm hle (Nat.sub_eq_zero_iff_le.mp hx.2)⟩
  left_inv x := rfl
  right_inv x := rfl

private theorem single_finite (a n : ℕ) (ha : 0 < a) : Finite {x : ℕ // a * x = n} :=
  Finite.of_injective (singleRepresentations a n ha) (singleRepresentations a n ha).injective

private theorem single_count (a n : ℕ) (ha : 0 < a) :
    Nat.card {x : ℕ // a * x = n} = Audit.A2920.repCount [a] n := by
  rw [Nat.card_congr (singleRepresentations a n ha), Nat.card_eq_fintype_card, Fintype.card_coe,
    Audit.A2920.repCount, if_neg ha.ne', Finset.card_eq_sum_ones, Finset.sum_filter] <;> rfl

private theorem pair_finite (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Finite {t : ℕ × ℕ // a * t.1 + b * t.2 = n} := by
  letI : ∀ i : Fin (n / a + 1), Finite {x : ℕ // b * x = n - a * (i : ℕ)} :=
    fun i => single_finite b (n - a * (i : ℕ)) hb
  let e := representationsByHead (fun x : ℕ => b * x) a n ha
  exact Finite.of_injective e e.injective

set_option maxHeartbeats 100000 in
private theorem pair_count (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Nat.card {t : ℕ × ℕ // a * t.1 + b * t.2 = n} = Audit.A2920.repCount [a,b] n := by
  letI : ∀ i : Fin (n / a + 1), Finite {x : ℕ // b * x = n - a * (i : ℕ)} :=
    fun i => single_finite b (n - a * (i : ℕ)) hb
  rw [Nat.card_congr (representationsByHead (fun x : ℕ => b * x) a n ha),
    Nat.card_sigma, Fin.sum_univ_eq_sum_range (fun i => Nat.card {x : ℕ // b * x = n - a * i}),
    Audit.A2920.repCount, if_neg ha.ne']
  exact Finset.sum_congr rfl fun i _ => single_count b (n - a * i) hb

set_option maxHeartbeats 100000 in
private theorem triple_count (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Audit.A2920s15.repCount a b c n = Audit.A2920.repCount [a,b,c] n := by
  letI : ∀ i : Fin (n / a + 1), Finite {t : ℕ × ℕ //
      b * t.1 + c * t.2 = n - a * (i : ℕ)} :=
    fun i => pair_finite b c (n - a * (i : ℕ)) hb hc
  let tail (t : ℕ × ℕ) : ℕ := b * t.1 + c * t.2
  have e : {t : ℕ × ℕ × ℕ // a * t.1 + b * t.2.1 + c * t.2.2 = n} ≃
      {t : ℕ × (ℕ × ℕ) // a * t.1 + tail t.2 = n} :=
    Equiv.subtypeEquivRight (fun t => by unfold tail; rw [Nat.add_assoc])
  unfold Audit.A2920s15.repCount
  rw [Nat.card_congr e, Nat.card_congr (representationsByHead tail a n ha),
    Nat.card_sigma, Fin.sum_univ_eq_sum_range (fun i => Nat.card {t : ℕ × ℕ //
      tail t = n - a * i}), Audit.A2920.repCount, if_neg ha.ne']
  exact Finset.sum_congr rfl fun i _ => pair_count b c (n - a * i) hb hc

set_option maxHeartbeats 100000 in
private theorem sylvester_agrees (a b c p : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Audit.A2920.pSylv [a,b,c] p = Audit.A2920s15.pSylvester a b c p := by
  unfold Audit.A2920.pSylv Audit.A2920s15.pSylvester
  rw [Set.ncard_ofPred]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun n => by rw [triple_count a b c n ha hb hc])

private theorem fib_agrees (i j p : ℕ) (hi : 3 ≤ i) (hj : 0 < j) :
    Audit.A2920.pSylv [Nat.fib i, Nat.fib (i + 2), Nat.fib j] p =
      Audit.A2920s15.pSylvester (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib j) p :=
  sylvester_agrees _ _ _ _
    (Nat.fib_pos.mpr (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hi))
    (Nat.fib_pos.mpr (Nat.zero_lt_succ (i + 1)))
    (Nat.fib_pos.mpr hj)

private def formula {K : Type} [DivisionRing K] (a b c d p r : ℕ) : K :=
  1 / 2 * (((a : K) + 2 * (p : K) * (c : K) - 1) * (b : K) - (a : K) + 1) -
    1 / 2 * (2 * (r : K) * (a : K) - ((r : K) + (p : K) + 1) * ((r : K) - (p : K)) * (c : K)) * (d : K)

set_option maxHeartbeats 100000 in
private theorem cast_formula (a b c d p r : ℕ) :
    ((formula a b c d p r : ℚ) : ℝ) = formula a b c d p r := by
  have half : (((1 / 2 : ℚ) : ℝ)) = 1 / 2 := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat 2]
  have hbase :
      (((((a : ℚ) + 2 * (p : ℚ) * (c : ℚ) - 1) * (b : ℚ) - (a : ℚ) + 1) : ℚ) : ℝ) =
        ((a : ℝ) + 2 * (p : ℝ) * (c : ℝ) - 1) * (b : ℝ) - (a : ℝ) + 1 := by
    rw [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_sub, Rat.cast_add,
      Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast a, Rat.cast_natCast b,
      Rat.cast_natCast c, Rat.cast_natCast p, Rat.cast_ofNat 2, Rat.cast_one]
  have htail :
      (((2 * (r : ℚ) * (a : ℚ) - ((r : ℚ) + (p : ℚ) + 1) * ((r : ℚ) - (p : ℚ)) * (c : ℚ)) : ℚ) : ℝ) =
        2 * (r : ℝ) * (a : ℝ) - ((r : ℝ) + (p : ℝ) + 1) * ((r : ℝ) - (p : ℝ)) * (c : ℝ) := by
    rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_add,
      Rat.cast_add, Rat.cast_sub, Rat.cast_natCast r, Rat.cast_natCast a, Rat.cast_natCast p,
      Rat.cast_natCast c, Rat.cast_ofNat 2, Rat.cast_one]
  unfold formula
  rw [Rat.cast_sub, Rat.cast_mul, half, hbase, Rat.cast_mul, Rat.cast_mul, half, htail, Rat.cast_natCast d]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2920.claim_15 ↔ Audit.A2920s15.claim_1 := by
  unfold Audit.A2920.claim_15 Audit.A2920s15.claim_1 Audit.A2920s15.rVal Audit.A2920s15.fibR
  refine forall_congr' (fun i => forall_congr' (fun k => forall_congr' (fun p =>
    imp_congr_right (fun hi => imp_congr_right (fun _ => ?_)))))
  let r := (Nat.fib i - 1) / Nat.fib k
  refine imp_congr (Nat.cast_le (α := ℚ) (m := p) (n := r)) ?_
  have hj : 0 < i + k := (Nat.zero_lt_succ 2).trans_le (hi.trans (Nat.le_add_right i k))
  rw [fib_agrees i (i + k) p hi hj]
  let N := Audit.A2920s15.pSylvester (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib (i + k)) p
  change ((N : ℚ) = formula (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib k) (Nat.fib (k - 2)) p r) ↔
    ((N : ℝ) = formula (Nat.fib i) (Nat.fib (i + 2)) (Nat.fib k) (Nat.fib (k - 2)) p r)
  rw [← cast_formula, ← Rat.cast_natCast N]
  exact (Rat.cast_injective (α := ℝ)).eq_iff.symm

end Sub.S2920s15
