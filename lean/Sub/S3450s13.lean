import Mathlib
import Audit.A3450
import Audit.A3450s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s13

open Audit.A3450 Audit.A3450s13 Finset

private theorem position {X : Type} [DecidableEq X] {k : ℕ}
    (S : Finset (Fin k → X)) (j : Fin k) (x : X) :
    positionSliceCard S j x = (S_j S j x).card := by
  rw [← Set.ncard_coe_finset]
  unfold positionSliceCard
  congr 1
  ext s
  simp [S_j]

private theorem monoCount {X : Type} {k r : ℕ} (hk : 0 < k)
    (S : Finset (Fin k → X)) (c : X → Fin r) :
    monochromaticCount S c = (S.filter fun s => ∃ i : Fin r, ∀ j : Fin k, c (s j) = i).card := by
  rw [← Set.ncard_coe_finset]
  unfold monochromaticCount
  congr 1
  ext s
  simp only [Set.mem_setOf_eq, mem_coe, mem_filter]
  apply and_congr Iff.rfl
  constructor
  · intro h
    exact ⟨c (s ⟨0,hk⟩), fun j => h j ⟨0,hk⟩⟩
  · rintro ⟨a, h⟩ i j
    exact (h i).trans (h j).symm

private theorem good {X : Type} [Fintype X] {r : ℕ} (g : Fin r → X → ℝ) :
    goodPointCount g = (univ.filter fun x => (1 / 2 : ℝ) ≤ ∑ i, g i x).card := by
  rw [← Set.ncard_coe_finset]
  unfold goodPointCount
  congr 1
  ext x
  simp

private theorem mean {X : Type} (S : Finset X) (f : X → ℝ) :
    expectationOver S f = avg S f := by
  unfold expectationOver avg
  rw [div_eq_mul_inv, mul_comm]

private theorem scale (k : ℕ) (β : ℝ) :
    β / 2 ^ (k+1) = (2 : ℝ) ^ (-(k+1 : ℤ)) * β := by
  rw [div_eq_mul_inv, zpow_neg, mul_comm]
  norm_cast

theorem solution : Audit.A3450.claim_13 ↔ Audit.A3450s13.claim_1 := by
  constructor
  · intro h k r hk hr β hb X _ S
    classical
    simp only [Audit.A3450s13.IsHomogeneous, position, monoCount hk, good, mean, scale]
    exact h k r hk hr β hb X S
  · intro h k r hk hr β hb X _ _ S
    have h' := h k r hk hr β hb X S
    simp only [Audit.A3450s13.IsHomogeneous, position, monoCount hk, good, mean, scale] at h'
    exact h'

end Sub.S3450s13
