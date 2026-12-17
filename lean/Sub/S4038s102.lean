import Mathlib
import Audit.A4038
import Audit.A4038s102

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4038s102

open scoped BigOperators Matrix

set_option maxHeartbeats 100000 in
private def sumCoordinates (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ i : Fin n, y i
  map_add' := by
    intro x y
    exact Finset.sum_add_distrib
  map_smul' := by
    intro c y
    change (∑ i : Fin n, c * y i) = c * ∑ i : Fin n, y i
    rw [Finset.mul_sum]

set_option maxHeartbeats 100000 in
private theorem centered_dimension (n : ℕ) (hn : 0 < n) :
    Module.finrank ℝ (sumCoordinates n).ker = n - 1 := by
  let i : Fin n := ⟨0, hn⟩
  have surj : Function.Surjective (sumCoordinates n) := by
    intro a
    refine ⟨fun j => if j = i then a else 0, ?_⟩
    change (∑ j : Fin n, if j = i then a else 0) = a
    exact Fintype.sum_ite_eq' i (fun _ => a)
  have h := (sumCoordinates n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top_of_surjective _ surj, finrank_top,
    Module.finrank_self, Module.finrank_fin_fun] at h
  have h' := congrArg (fun k : ℕ => k - 1) h
  change (1 + Module.finrank ℝ (sumCoordinates n).ker) - 1 = n - 1 at h'
  rw [Nat.add_comm 1, Nat.add_sub_cancel] at h'
  exact h'

set_option maxHeartbeats 100000 in
private theorem rank_criterion {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (hn : 0 < n) (hcenter : ∀ j, ∑ i, X i j = 0) :
    (∀ y : Fin n → ℝ, (∑ i, y i) = 0 → ∃ b : Fin m → ℝ, X *ᵥ b = y) ↔ X.rank = n - 1 := by
  let K := (sumCoordinates n).ker
  have subset : LinearMap.range X.mulVecLin ≤ K := by
    intro y hy
    obtain ⟨b, rfl⟩ := hy
    change (∑ i : Fin n, ∑ j : Fin m, X i j * b j) = 0
    rw [Finset.sum_comm]
    calc
      (∑ j : Fin m, ∑ i : Fin n, X i j * b j) = ∑ _j : Fin m, (0 : ℝ) :=
        Finset.sum_congr rfl (fun j _ => by rw [← Finset.sum_mul, hcenter j, zero_mul])
      _ = 0 := Finset.sum_const_zero
  have hk : Module.finrank ℝ K = n - 1 := centered_dimension n hn
  constructor
  · intro h
    have same : LinearMap.range X.mulVecLin = K :=
      le_antisymm subset (fun y hy => h y hy)
    unfold Matrix.rank
    rw [same]
    exact hk
  · intro h y hy
    have same : LinearMap.range X.mulVecLin = K :=
      Submodule.eq_of_le_of_finrank_eq subset (h.trans hk.symm)
    have hymem : y ∈ K := hy
    rw [← same] at hymem
    exact hymem

set_option maxHeartbeats 100000 in
private theorem fit_agrees {n m : ℕ} (Y : Audit.A4038.lsrX n m) (b : Fin m → ℝ) :
    ((fun i j => Y j i) : Matrix (Fin n) (Fin m) ℝ) *ᵥ b = Audit.A4038.lsrFit Y b := by
  funext i
  change (∑ j : Fin m, Y j i * b j) = ∑ j : Fin m, b j * Y j i
  exact Finset.sum_congr rfl (fun j _ => mul_comm (Y j i) (b j))

private theorem loss_agrees {n : ℕ} (v : Fin n → ℝ) :
    Audit.A4038.lsrLoss v = ∑ i : Fin n, (v i)^2 := by
  unfold Audit.A4038.lsrLoss Audit.A4038.lsrDot
  exact Finset.sum_congr rfl (fun i _ => (pow_two (v i)).symm)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4038.claim_102 ↔ Audit.A4038s102.claim_1 := by
  unfold Audit.A4038.claim_102 Audit.A4038s102.claim_1
  constructor
  · intro first n m hn hm X hcenter hnorm
    rcases lt_or_eq_of_le (show 1 ≤ n from hn) with hn' | rfl
    · let Y : Audit.A4038.lsrX n m := fun j i => X i j
      have wide : Audit.A4038.lsrWide Y :=
        fun j => ⟨hcenter j, (loss_agrees (Y j)).trans (hnorm j)⟩
      have fills := first n m hn' hm Y wide
      apply (rank_criterion X hn hcenter).1
      intro y hy
      obtain ⟨b, hb⟩ := fills y hy
      exact ⟨b, (fit_agrees Y b).trans hb⟩
    · have hz : X = 0 := by
        apply Matrix.ext
        intro i j
        have h := hcenter j
        rw [Fin.sum_univ_one] at h
        exact (Fin.eq_zero i).symm ▸ h
      rw [hz, Matrix.rank_zero]
  · intro second n m hn hm Y hw
    let X : Matrix (Fin n) (Fin m) ℝ := fun i j => Y j i
    have hcenter : ∀ j, ∑ i, X i j = 0 := fun j => (hw j).1
    have hnorm : ∀ j, ∑ i, (X i j)^2 = 1 :=
      fun j => (loss_agrees (Y j)).symm.trans (hw j).2
    have hn' : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn
    have h := (rank_criterion X hn' hcenter).2 (second n m hn' hm X hcenter hnorm)
    intro y hy
    obtain ⟨b, hb⟩ := h y hy
    exact ⟨b, (fit_agrees Y b).symm.trans hb⟩

end Sub.S4038s102
