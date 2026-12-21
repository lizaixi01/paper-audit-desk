import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2606s8

def IsWeighingMatrix (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, W i j = 1 ∨ W i j = -1 ∨ W i j = 0) ∧
  W * W.transpose = (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

def AreUnbiased (n k : ℕ) (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsWeighingMatrix n k W₁ ∧
  IsWeighingMatrix n k W₂ ∧
  IsWeighingMatrix n k ((1 / Real.sqrt (k : ℝ)) • (W₁ * W₂.transpose))

def ExistsMUWM (f n k : ℕ) : Prop :=
  ∃ S : Finset (Matrix (Fin n) (Fin n) ℝ),
    S.card = f ∧
    (∀ W ∈ S, IsWeighingMatrix n k W) ∧
    (∀ W₁ ∈ S, ∀ W₂ ∈ S, W₁ ≠ W₂ → AreUnbiased n k W₁ W₂)

def claim_1 : Prop :=
  ∀ (n q : ℕ), 1 < n →
    (∃ W : Matrix (Fin n) (Fin n) ℝ, IsWeighingMatrix n (n - 1) W) →
    IsPrimePow q → n ≤ q →
    ExistsMUWM (q - 1) (n * q) ((n - 1) ^ 2)

end Audit.A2606s8
