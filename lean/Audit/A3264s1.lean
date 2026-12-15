import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3264s1

def quad (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * P i j * x j

noncomputable def eNorm (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (quad n P x)

def realOp (n : ℕ) (φ : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, (φ i j : ℝ) * x j

noncomputable def opNorm (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (φ : Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  sSup {y : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ y = eNorm n P (realOp n φ x) / eNorm n P x}

noncomputable def height (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (φ : Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  max 1 (opNorm n P φ)

noncomputable def heightClass (n : ℕ) (φ : Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  sSup {y : ℝ | ∃ i : Fin n, ∃ j : Fin n, y = |(φ i j : ℝ)|}

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ P : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, P i j = P j i) →
      (∀ x : Fin n → ℝ, x ≠ 0 → 0 < quad n P x) →
      ∃ C : ℝ, 0 < C ∧
        ∀ φ : Matrix (Fin n) (Fin n) ℤ,
          (1 / C) * heightClass n φ ≤ height n P φ ∧
          height n P φ ≤ C * heightClass n φ

end Audit.A3264s1
