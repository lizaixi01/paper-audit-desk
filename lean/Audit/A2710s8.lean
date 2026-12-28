import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s8

open scoped BigOperators

noncomputable def uotVecSum {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, v i

noncomputable def uotRowSums {n : ℕ} (X : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, X i j

noncomputable def uotColSums {n : ℕ} (X : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  fun j => ∑ i : Fin n, X i j

noncomputable def uotTotalMass {n : ℕ} (X : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, X i j

noncomputable def uotKL {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i * Real.log (x i / y i) - x i + y i)

noncomputable def uotInner {n : ℕ} (C X : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, C i j * X i j

noncomputable def uotEntropy {n : ℕ} (X : Fin n → Fin n → ℝ) : ℝ :=
  -(∑ i : Fin n, ∑ j : Fin n, X i j * (Real.log (X i j) - 1))

noncomputable def uotF {n : ℕ} (C : Fin n → Fin n → ℝ) (A B : Fin n → ℝ) (τ : ℝ)
    (X : Fin n → Fin n → ℝ) : ℝ :=
  uotInner C X + τ * uotKL (uotRowSums X) A + τ * uotKL (uotColSums X) B

noncomputable def uotG {n : ℕ} (C : Fin n → Fin n → ℝ) (A B : Fin n → ℝ) (η τ : ℝ)
    (X : Fin n → Fin n → ℝ) : ℝ :=
  uotInner C X - η * uotEntropy X + τ * uotKL (uotRowSums X) A + τ * uotKL (uotColSums X) B

def uotNonneg {n : ℕ} (X : Fin n → Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ∀ j : Fin n, 0 ≤ X i j

def uotIsMinF {n : ℕ} (C : Fin n → Fin n → ℝ) (A B : Fin n → ℝ) (τ : ℝ)
    (X : Fin n → Fin n → ℝ) : Prop :=
  uotNonneg X ∧ ∀ Y : Fin n → Fin n → ℝ, uotNonneg Y → uotF C A B τ X ≤ uotF C A B τ Y

def uotIsMinG {n : ℕ} (C : Fin n → Fin n → ℝ) (A B : Fin n → ℝ) (η τ : ℝ)
    (X : Fin n → Fin n → ℝ) : Prop :=
  uotNonneg X ∧ ∀ Y : Fin n → Fin n → ℝ, uotNonneg Y → uotG C A B η τ X ≤ uotG C A B η τ Y

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (A B : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (τ η : ℝ),
      (∀ i : Fin n, 0 < A i) →
      (∀ j : Fin n, 0 < B j) →
      (∀ i : Fin n, ∀ j : Fin n, 0 ≤ C i j) →
      0 < uotVecSum A →
      0 < uotVecSum B →
      0 < τ →
      0 < η →
      4 * η * Real.log (n : ℝ) ≤ τ →
      ∀ (Xstar Xhat : Fin n → Fin n → ℝ),
        uotIsMinG C A B η τ Xstar →
        uotIsMinF C A B τ Xhat →
          (uotTotalMass Xstar ≤
            (1 / 2 + (η * Real.log (n : ℝ)) /
              (2 * τ - 2 * η * Real.log (n : ℝ))) *
              (uotVecSum A + uotVecSum B) +
              1 / (6 * Real.log (n : ℝ))) ∧
          (uotTotalMass Xhat ≤ (uotVecSum A + uotVecSum B) / 2)

end Audit.A2710s8
