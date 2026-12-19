import Mathlib
import Audit.A6905

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7588

open scoped BigOperators
open Audit.A6905

lemma blockM0_pow_apply {mu n : ℕ} (i : ℕ) (a b : Fin mu × Fin n) :
    (Audit.A6905.blockM0 mu n ^ i) a b =
      if b.1.val = a.1.val - i ∧ b.2 = a.2 then (1 : ℝ) else 0 := by
  induction i generalizing a b with
  | zero =>
      simp only [pow_zero, Matrix.one_apply, Nat.sub_zero]
      by_cases h : a = b
      · subst h
        simp
      · have h2 : ¬ (b.1.val = a.1.val ∧ b.2 = a.2) := by
          rintro ⟨h1, h2⟩
          exact h (Prod.ext (Fin.ext h1.symm) h2.symm)
        rw [if_neg h, if_neg h2]
  | succ i ih =>
      rw [pow_succ, Matrix.mul_apply]
      have hc : a.1.val - i < mu := lt_of_le_of_lt (Nat.sub_le _ _) a.1.isLt
      have hsum : (∑ j, (blockM0 mu n ^ i) a j * blockM0 mu n j b) =
          (blockM0 mu n ^ i) a (⟨a.1.val - i, hc⟩, a.2) * blockM0 mu n (⟨a.1.val - i, hc⟩, a.2) b := by
        refine Finset.sum_eq_single (s := Finset.univ)
          (a := (⟨⟨a.1.val - i, hc⟩, a.2⟩ : Fin mu × Fin n))
          (f := fun j => (blockM0 mu n ^ i) a j * blockM0 mu n j b) ?_ ?_
        · intro j _ hj
          rw [ih a j]
          have hj' : ¬ (j.1.val = a.1.val - i ∧ j.2 = a.2) := by
            rintro ⟨h1, h2⟩
            exact hj (Prod.ext (Fin.ext h1) h2)
          rw [if_neg hj', zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have hone : (blockM0 mu n ^ i) a (⟨a.1.val - i, hc⟩, a.2) = 1 := by
        rw [ih a (⟨a.1.val - i, hc⟩, a.2), if_pos]
        exact ⟨by simp, rfl⟩
      rw [hsum, hone, one_mul]
      simp only [blockM0]
      have hCQ : ((a.1.val - i = 0 ∧ b.1.val = 0) ∨ b.1.val + 1 = a.1.val - i) ↔
          b.1.val = a.1.val - (i + 1) := by omega
      by_cases h2 : a.2 = b.2 <;> by_cases hQ : b.1.val = a.1.val - (i + 1)
      · rw [if_pos (hCQ.mpr hQ), if_pos h2, if_pos ⟨hQ, h2.symm⟩]
      · rw [if_neg (fun h => hQ (hCQ.mp h)), if_neg (fun h => hQ h.1)]
      · rw [if_pos (hCQ.mpr hQ), if_neg h2, if_neg (fun h => h2 h.2.symm)]
      · rw [if_neg (fun h => hQ (hCQ.mp h)), if_neg (fun h => hQ h.1)]

lemma blockN_nonneg {mu n : ℕ} (A : Fin mu → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ (j : Fin mu) (r c : Fin n), 0 ≤ A j r c) (a b : Fin mu × Fin n) :
    0 ≤ blockN A a b := by
  rw [blockN]
  split_ifs with hh
  · exact hA _ _ _
  · exact le_refl 0

lemma blockM_nonneg {mu n : ℕ} (A : Fin mu → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ (j : Fin mu) (r c : Fin n), 0 ≤ A j r c) (i : ℕ) (a b : Fin mu × Fin n) :
    0 ≤ blockM A i a b := by
  rw [blockM, Matrix.add_apply]
  exact add_nonneg (by rw [blockM0_pow_apply]; split_ifs <;> norm_num) (blockN_nonneg A hA a b)

lemma reach_block_up {mu n : ℕ} (h : 0 < mu) (A : Fin mu → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ (j : Fin mu) (r c : Fin n), 0 ≤ A j r c) (i : ℕ) (hi : 1 ≤ i)
    (c : Fin n) (d : Fin mu) :
    graphReachB (blockM A i) (⟨0, h⟩, c) (d, c) := by
  have hkey : ∀ m, ∀ (d : Fin mu), d.val = m →
      graphReachB (blockM A i) (⟨0, h⟩, c) (d, c) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro d hd
      by_cases hm : m ≤ i
      · apply Relation.ReflTransGen.single
        show 0 < blockM A i (d, c) (⟨0, h⟩, c)
        have h1 : (blockM0 mu n ^ i) (d, c) (⟨0, h⟩, c) = 1 := by
          rw [blockM0_pow_apply, if_pos]
          exact ⟨by rw [hd]; exact (Nat.sub_eq_zero_of_le hm).symm, rfl⟩
        rw [blockM, Matrix.add_apply, h1]
        have := blockN_nonneg A hA (d, c) (⟨0, h⟩, c)
        linarith
      · push_neg at hm
        have hlt : m - i < m := by omega
        have hrec : graphReachB (blockM A i) (⟨0, h⟩, c) (⟨m - i, by omega⟩, c) :=
          ih (m - i) hlt (⟨m - i, by omega⟩) rfl
        have hedge : graphEdgeB (blockM A i) (⟨m - i, by omega⟩, c) (d, c) := by
          show 0 < blockM A i (d, c) (⟨m - i, by omega⟩, c)
          have h1 : (blockM0 mu n ^ i) (d, c) (⟨m - i, by omega⟩, c) = 1 := by
            rw [blockM0_pow_apply, if_pos]
            exact ⟨by simp; omega, rfl⟩
          rw [blockM, Matrix.add_apply, h1]
          have := blockN_nonneg A hA (d, c) (⟨m - i, by omega⟩, c)
          linarith
        exact hrec.tail hedge
  exact hkey d.val d rfl
lemma reach_of_blockF_pos {mu n : ℕ} (h : 0 < mu) (A : Fin mu → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ (j : Fin mu) (r c : Fin n), 0 ≤ A j r c) (i : ℕ) (hi : 1 ≤ i)
    {w w' : Fin n} (hpos : 0 < blockF h (blockM A i) w' w) :
    graphReachB (blockM A i) (⟨0, h⟩, w) (⟨0, h⟩, w') := by
  have hsum : 0 < ∑ b : Fin mu, blockM A i (⟨0, h⟩, w') (b, w) := hpos
  obtain ⟨b, -, hb⟩ :=
    (Finset.sum_pos_iff_of_nonneg (s := Finset.univ)
      (f := fun b => blockM A i (⟨0, h⟩, w') (b, w)) (fun b _ => blockM_nonneg A hA i _ _)).mp hsum
  have hsplit : blockM A i (⟨0, h⟩, w') (b, w) =
      (blockM0 mu n ^ i) (⟨0, h⟩, w') (b, w) + blockN A (⟨0, h⟩, w') (b, w) := by
    rw [blockM, Matrix.add_apply]
  rw [hsplit, blockM0_pow_apply, blockN] at hb
  simp only [Fin.val_zero, Nat.zero_sub] at hb
  by_cases hb0 : b.val = 0 ∧ w = w'
  · obtain ⟨-, hw⟩ := hb0
    subst hw
    exact Relation.ReflTransGen.refl
  · have hApos : 0 < A b w' w := by
      rw [if_neg hb0] at hb
      simpa using hb
    refine (reach_block_up h A hA i hi w b).tail ?_
    show 0 < blockM A i (⟨0, h⟩, w') (b, w)
    rw [hsplit, blockM0_pow_apply, blockN]
    have h0 : 0 ≤ (if b.val = 0 ∧ w = w' then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h1 : 0 ≤ A b w' w := le_of_lt hApos
    have hgoal : 0 < (if b.val = 0 ∧ w = w' then (1 : ℝ) else 0) + A b w' w := by linarith
    simpa using hgoal

theorem prove_claim_7 : Audit.A6905.claim_7 := by
  intro mu n h A hA i hi1 him hst
  obtain ⟨root, hroot⟩ := hst
  have hlift : ∀ a b : Fin n, graphReachB (blockF h (blockM A i)) a b →
      graphReachB (blockM A i) (⟨0, h⟩, a) (⟨0, h⟩, b) := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail hbc hr ih =>
        exact ih.trans (reach_of_blockF_pos h A hA i hi1 hr)
  refine ⟨(⟨0, h⟩, root), ?_, ?_⟩
  · have h1 : (blockM0 mu n ^ i) (⟨0, h⟩, root) (⟨0, h⟩, root) = 1 := by
      rw [blockM0_pow_apply, if_pos]
      exact ⟨by simp, rfl⟩
    rw [blockM, Matrix.add_apply, h1]
    have := blockN_nonneg A hA (⟨0, h⟩, root) (⟨0, h⟩, root)
    linarith
  · intro v
    obtain ⟨d, e⟩ := v
    exact (hlift root e (hroot e)).trans (reach_block_up h A hA i hi1 e d)

end Sub.S7588
