import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s57

noncomputable def vectorNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (v i) ^ 2)

noncomputable def matrixOperatorNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup { c : ℝ |
    ∃ v : Fin n → ℝ,
      vectorNorm v ≤ 1 ∧
      c = vectorNorm (fun i : Fin m => ∑ j : Fin n, A i j * v j) }

def matrixInner {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

noncomputable def matrixNuclearNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup { c : ℝ |
    ∃ Y : Matrix (Fin m) (Fin n) ℝ,
      matrixOperatorNorm Y ≤ 1 ∧
      c = matrixInner Y A }

def IsSubgradient {m n : ℕ}
    (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (X Y : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ Z : Matrix (Fin m) (Fin n) ℝ,
    f X + (matrixInner Y Z - matrixInner Y X) ≤ f Z

noncomputable def sampling {n₁ n₂ : ℕ}
    (Ω : Finset (Fin n₁ × Fin n₂))
    (X : Matrix (Fin n₁) (Fin n₂) ℝ) : Ω → ℝ :=
  fun p => X p.1.1 p.1.2

noncomputable def samplingAdjoint {n₁ n₂ : ℕ}
    (Ω : Finset (Fin n₁ × Fin n₂))
    (dual : Ω → ℝ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  fun i j =>
    if h : (i, j) ∈ Ω then
      dual ⟨(i, j), h⟩
    else
      0

def IsSolution {n₁ n₂ : ℕ}
    (M X : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)) : Prop :=
  sampling Ω X = sampling Ω M ∧
    ∀ Z : Matrix (Fin n₁) (Fin n₂) ℝ,
      sampling Ω Z = sampling Ω M →
        matrixNuclearNorm X ≤ matrixNuclearNorm Z

def claim_1 : Prop :=
  ∀ (n₁ n₂ : ℕ)
    (M X : Matrix (Fin n₁) (Fin n₂) ℝ)
    (Ω : Finset (Fin n₁ × Fin n₂)),
    sampling Ω X = sampling Ω M →
    (∃ dual : Ω → ℝ,
      IsSubgradient matrixNuclearNorm X (samplingAdjoint Ω dual)) →
    IsSolution M X Ω

end Audit.A10219s57
