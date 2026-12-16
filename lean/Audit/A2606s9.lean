import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2606s9

open Matrix

def innr {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i

def isWeighingMatrix {n : ℕ} (k : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, W i j = 1 ∨ W i j = -1 ∨ W i j = 0) ∧
    ∀ i j, (W * Wᵀ) i j = if i = j then k else 0

def unbiasedWM {n : ℕ} (k : ℝ) (W₁ W₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  isWeighingMatrix k W₁ ∧ isWeighingMatrix k W₂ ∧
    isWeighingMatrix k ((1 / Real.sqrt k) • (W₁ * W₂ᵀ))

def setOfMUWM (f n : ℕ) (k : ℝ) : Prop :=
  ∃ Ws : Fin f → Matrix (Fin n) (Fin n) ℝ,
    (∀ i, isWeighingMatrix k (Ws i)) ∧
      ∀ i j, i ≠ j → unbiasedWM k (Ws i) (Ws j)

def AX {n : ℕ} (X : Finset (Fin n → ℝ)) : Set ℝ :=
  {a | ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ innr x y = a}

def isOrthonormalBasis {n : ℕ} (X : Finset (Fin n → ℝ)) : Prop :=
  X.card = n ∧ (∀ x ∈ X, innr x x = 1) ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → innr x y = 0

def onSphere {n : ℕ} (x : Fin n → ℝ) : Prop := innr x x = 1

def claim_1 : Prop :=
  ∀ (f n : ℕ) (k : ℝ),
    1 ≤ f → 1 ≤ n → 1 ≤ k → 2 ≤ f →
      (setOfMUWM f n k ↔
        ∃ (X : Finset (Fin n → ℝ)) (Xs : Fin (f + 1) → Finset (Fin n → ℝ)),
          (∀ x ∈ X, onSphere x) ∧
          AX X = {1 / Real.sqrt k, -(1 / Real.sqrt k), 0} ∧
          (∀ x, x ∈ X ↔ ∃ i, x ∈ Xs i) ∧
          (∀ i j, i ≠ j → ∀ x, x ∈ Xs i → x ∉ Xs j) ∧
          ∀ i, isOrthonormalBasis (Xs i))

end Audit.A2606s9
