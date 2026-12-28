import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s23

open scoped BigOperators

noncomputable def euclideanNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (x i) ^ 2)

noncomputable def euclideanDistance {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  euclideanNorm (fun i : Fin d => x i - y i)

noncomputable def distanceMatrix {n d : ℕ} (Z : Fin n → Fin d → ℝ) : Fin n → Fin n → ℝ :=
  fun k l => euclideanDistance (Z k) (Z l)

noncomputable def rowMean {n : ℕ} (a : Fin n → Fin n → ℝ) (k : Fin n) : ℝ :=
  (∑ l : Fin n, a k l) / (n : ℝ)

noncomputable def columnMean {n : ℕ} (a : Fin n → Fin n → ℝ) (l : Fin n) : ℝ :=
  (∑ k : Fin n, a k l) / (n : ℝ)

noncomputable def totalMean {n : ℕ} (a : Fin n → Fin n → ℝ) : ℝ :=
  (∑ k : Fin n, ∑ l : Fin n, a k l) / (n : ℝ) ^ 2

noncomputable def doubleCenter {n : ℕ} (a : Fin n → Fin n → ℝ) (k l : Fin n) : ℝ :=
  a k l - rowMean a k - columnMean a l + totalMean a

noncomputable def vnSq {n p q : ℕ} (X : Fin n → Fin p → ℝ) (Y : Fin n → Fin q → ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) *
    ∑ k : Fin n, ∑ l : Fin n,
      doubleCenter (distanceMatrix X) k l *
        doubleCenter (distanceMatrix Y) k l

noncomputable def s1 {n p q : ℕ} (X : Fin n → Fin p → ℝ) (Y : Fin n → Fin q → ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) *
    ∑ k : Fin n, ∑ l : Fin n,
      distanceMatrix X k l * distanceMatrix Y k l

noncomputable def s2 {n p q : ℕ} (X : Fin n → Fin p → ℝ) (Y : Fin n → Fin q → ℝ) : ℝ :=
  ((1 / (n : ℝ) ^ 2) * ∑ k : Fin n, ∑ l : Fin n, distanceMatrix X k l) *
    ((1 / (n : ℝ) ^ 2) * ∑ k : Fin n, ∑ l : Fin n, distanceMatrix Y k l)

noncomputable def s3 {n p q : ℕ} (X : Fin n → Fin p → ℝ) (Y : Fin n → Fin q → ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 3) *
    ∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
      distanceMatrix X k l * distanceMatrix Y k m

noncomputable def claim_1 : Prop :=
  ∀ (p q n : ℕ), 0 < p → 0 < q → 0 < n →
    ∀ (X : Fin n → Fin p → ℝ) (Y : Fin n → Fin q → ℝ),
      vnSq X Y = s1 X Y + s2 X Y - 2 * s3 X Y

end Audit.A10234s23
