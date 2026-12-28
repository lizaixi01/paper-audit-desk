import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s30

noncomputable def sisIntegerPart (n : ℕ) (γ : ℝ) : ℕ :=
  Nat.floor (γ * (n : ℝ))

noncomputable def componentwiseRegression {n p : ℕ}
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  fun j => (Finset.univ : Finset (Fin n)).sum (fun i => X i j * y i)

noncomputable def standardizedColumns {n p : ℕ}
    (X : Fin n → Fin p → ℝ) : Prop :=
  ∀ j : Fin p,
    ((Finset.univ : Finset (Fin n)).sum (fun i => X i j) = 0) ∧
    ((Finset.univ : Finset (Fin n)).sum (fun i => (X i j) ^ 2) =
      (n : ℝ) - 1)

noncomputable def sisSubmodel {p : ℕ} (ω : Fin p → ℝ) (k : ℕ)
    (S : Finset (Fin p)) : Prop :=
  S.card = k ∧
    ∀ i : Fin p, i ∈ S → ∀ j : Fin p, j ∉ S → |ω j| ≤ |ω i|

noncomputable def sisSubmodels {p : ℕ} (ω : Fin p → ℝ) (k : ℕ) :
    Set (Finset (Fin p)) :=
  {S : Finset (Fin p) | sisSubmodel ω k S}

def claim_1 : Prop :=
  ∀ (n p : ℕ), 2 ≤ n → 0 < p →
  ∀ (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ),
    standardizedColumns X →
  ∀ γ : ℝ, 0 < γ → γ < 1 →
  ∀ c : ℝ, 0 < c →
    sisSubmodels
        (fun j : Fin p => c * (componentwiseRegression X y j))
        (sisIntegerPart n γ) =
      sisSubmodels
        (componentwiseRegression X y)
        (sisIntegerPart n γ)

end Audit.A10236s30
