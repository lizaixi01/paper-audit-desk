import Mathlib
import Audit.A3555
import Audit.A3555s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3555s27

open Audit.A3555 Audit.A3555s27

private theorem unif {n k : ℕ} (hk : 1 ≤ k) {H : Finset (Finset (Fin n))}
    (h : ∀ e ∈ H, e.card = k) : isUniformHypergraph k H :=
  ⟨fun e he => Finset.card_pos.mp ((h e he).symm ▸ (show 0 < k from hk)), h⟩

private theorem emptyBound (n k Δ : ℕ) (lam : ℝ) (hl : 0 ≤ lam) (F : Finset (Finset (Fin n))) :
    (badBijectionCount k Δ lam ∅ F : ℝ) / Fintype.card (Equiv.Perm (Fin n)) ≤
      2 * Real.exp (-(lam ^ 2) / (2 * (2 * (k : ℝ) + 1) ^ 2 * (Δ : ℝ) ^ 2)) := by
  have nn := mul_nonneg hl (Real.sqrt_nonneg (n:ℝ))
  have z : badBijectionCount k Δ lam ∅ F = 0 := by
    simp [badBijectionCount, edgeImageCount,not_lt_of_ge nn]
  rw [z,Nat.cast_zero,zero_div]
  positivity

private theorem monoBound (k d Δ : ℕ) (lam : ℝ) (hd : 0 < d) (le : d ≤ Δ) :
    2 * Real.exp (-(lam ^ 2) / (2 * (2 * (k : ℝ) + 1) ^ 2 * (d : ℝ) ^ 2)) ≤
    2 * Real.exp (-(lam ^ 2) / (2 * (2 * (k : ℝ) + 1) ^ 2 * (Δ : ℝ) ^ 2)) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp,neg_div,neg_div,neg_le_neg_iff]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast le) 2) (by positivity)

theorem solution : Audit.A3555.claim_27 ↔ Audit.A3555s27.claim_1 := by
  constructor
  · intro h n k Δ lam _ hk hd hl H F u v degree
    obtain ⟨bound,x,hx⟩ := degree
    have pos : 0 < (H.filter fun e => x ∈ e).card := by
      change 0 < hyperedgeDegree H x
      rwa [hx]
    obtain ⟨e,he⟩ := Finset.card_pos.mp pos
    have small := e.card_le_univ
    rw [Fintype.card_fin,u.2 e (Finset.mem_filter.mp he).1] at small
    exact h k n Δ hk small hd lam hl.le H F u.2 v.2 bound
  · intro h k n Δ hk kn hd lam hl H F u v degree
    have hn : 0 < n := hk.trans kn
    change (badBijectionCount k Δ lam H F : ℝ) / Fintype.card (Equiv.Perm (Fin n)) ≤ _
    rcases hl.eq_or_lt with rfl | hl
    · have bound : (badBijectionCount k Δ 0 H F : ℝ) ≤ Fintype.card (Equiv.Perm (Fin n)) := by
        exact_mod_cast Finset.card_le_univ _
      have pos : (0:ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
      apply le_trans ((div_le_one pos).mpr bound)
      norm_num
    by_cases emp : H = ∅
    · subst H
      exact emptyBound n k Δ lam hl.le F
    obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr emp
    obtain ⟨x,hx⟩ := (unif hk u).1 e he
    obtain ⟨y,_,hy⟩ := Finset.exists_max_image Finset.univ (hyperedgeDegree H) ⟨x,Finset.mem_univ _⟩
    have pos : 0 < hyperedgeDegree H y :=
      lt_of_lt_of_le (Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hx⟩⟩) (hy x (Finset.mem_univ _))
    have maxDeg : hasMaximumDegree H (hyperedgeDegree H y) :=
      ⟨fun z => hy z (Finset.mem_univ _), y, rfl⟩
    exact (h n k _ lam hn hk pos hl H F (unif hk u) (unif hk v) maxDeg).trans
      (monoBound k _ Δ lam pos (degree y))

end Sub.S3555s27
