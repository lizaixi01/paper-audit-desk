import Mathlib
import Audit.A10219
import Audit.A10219s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s29

open Audit.A10219 Audit.A10219s29 Finset

private theorem mean_bits (n : ℕ) (p : ℝ) : expectation n p = (n : ℝ) * p := by
  let w (b : Bool) : ℝ := if b then p else 1 - p
  let z (b : Bool) : ℝ := if b then 1 else 0
  have single (i : Fin n) :
      (∑ x : Fin n → Bool, z (x i) * mass n p x) = p := by
    let g (j : Fin n) (b : Bool) := (if j = i then z b else 1) * w b
    calc
      _ = ∑ x : Fin n → Bool, ∏ j : Fin n, g j (x j) := by
        apply sum_congr rfl
        intro x _
        simp only [g, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
        rfl
      _ = ∏ j : Fin n, ∑ b : Bool, g j b := (Fintype.prod_sum g).symm
      _ = p := by
        rw [prod_eq_single i]
        · simp [g, w, z]
        · intro j _ hj
          simp [g, w, hj]
        · simp
  change (∑ x : Fin n → Bool, (∑ i, z (x i)) * mass n p x) = _
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [single]

private theorem tail_bits (n : ℕ) (p t : ℝ) :
    probGreater n p t = binTail n p (t * (n * p)) := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun x => univ.filter fun i => x i = true
      invFun := fun s i => decide (i ∈ s)
      left_inv := by intro x; funext i; simp
      right_inv := by intro s; ext i; simp }
  let f (k : ℕ) := if t * (n * p) < (k : ℝ) then p ^ k * (1 - p) ^ (n-k) else 0
  unfold probGreater
  rw [mean_bits]
  calc
    _ = ∑ s : Finset (Fin n), f s.card := by
      refine Fintype.sum_equiv e _ _ ?_
      intro x
      have h : (univ.filter (fun i => ¬ x i = true)).card =
          n - (univ.filter (fun i => x i = true)).card := by
        rw [filter_not, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      simp only [bitsum, sum_boole, mass, prod_ite, prod_const, h]
      rfl
    _ = _ := by
      rw [← powerset_univ, sum_powerset_apply_card f, card_univ, Fintype.card_fin]
      apply sum_congr rfl
      intro k _
      simp only [nsmul_eq_mul, f]
      split <;> simp [mul_assoc]

theorem solution : Audit.A10219.claim_29 ↔ Audit.A10219s29.claim_1 := by
  constructor
  · intro h n p hp hq t ht
    rw [tail_bits, mean_bits, ← neg_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [binTail]
    · exact h n p t hn hp hq ht
  · intro h n p t _ hp hq ht
    have r := h n p hp hq t ht
    rw [tail_bits, mean_bits, ← neg_mul] at r
    exact r

end Sub.S10219s29
