import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9034

def orthoplexSubset {D N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin D)) (r : ℝ) : Prop :=
  ∃ v : Fin D → EuclideanSpace ℝ (Fin D),
    (∀ k, ‖v k‖ = r) ∧
    (∀ k l, k ≠ l → inner ℝ (v k) (v l) = 0) ∧
    (∀ i, ∃ k, x i = v k ∨ x i = -v k)

def claim_1 : Prop :=
  ∀ (m n N : ℕ), 0 < m → 0 < n → n ≤ m →
    m * (m + 1) / 2 < N →
    let D := m * (m + 1) / 2 - 1
    let r2 := (n : ℝ) * ((m : ℝ) - n) / m
    ∀ x : Fin N → EuclideanSpace ℝ (Fin D),
      Function.Injective x →
      (∀ i, ‖x i‖ ^ 2 = r2) →
      (∃ i j : Fin N, i ≠ j ∧ (1 / 2 : ℝ) * ‖x i - x j‖ ^ 2 ≤ r2) ∧
      ((∀ i j : Fin N, i ≠ j →
          r2 ≤ (1 / 2 : ℝ) * ‖x i - x j‖ ^ 2) →
        N ≤ 2 * D ∧ (N = 2 * D → orthoplexSubset x (Real.sqrt r2))) ∧
      ((N ≤ 2 * D ∧ orthoplexSubset x (Real.sqrt r2)) →
        ∀ i j : Fin N, i ≠ j → r2 ≤ (1 / 2 : ℝ) * ‖x i - x j‖ ^ 2)

end Audit.A9034
