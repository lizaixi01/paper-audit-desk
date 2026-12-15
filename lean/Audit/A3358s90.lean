import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s90

def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Matrix (Fin n) (Fin m) ℝ) (y : Fin n → ℝ),
    0 < m →
    (∑ i : Fin n, y i) = 0 →
    (∀ j : Fin m, (∑ i : Fin n, X i j) = 0) →
    (∀ j : Fin m, (∑ i : Fin n, (X i j) ^ 2) = 1) →
    LinearIndependent ℝ (fun j : Fin m => (fun i : Fin n => X i j)) →
    ∀ (β : Fin m → ℝ) (u : Fin n → ℝ),
      let mu : Fin n → ℝ := fun i => ∑ j : Fin m, X i j * β j
      let c : Fin m → ℝ := fun j => ∑ i : Fin n, X i j * (y i - mu i)
      let C : ℝ := ⨆ j : Fin m, |c j|
      let s : Fin m → ℝ := fun j => (SignType.sign (c j) : ℝ)
      (∑ i : Fin n, (u i) ^ 2) = 1 →
      u ∈ Submodule.span ℝ (Set.range
        (fun j : {j : Fin m // |c j| = C} =>
          (fun i : Fin n => s j.val * X i j.val))) →
      HasDerivWithinAt
        (fun γ : ℝ => ⨆ j : Fin m, |c j - γ * (∑ i : Fin n, X i j * u i)|)
        (- ⨅ j : {j : Fin m // |c j| = C},
          |∑ i : Fin n, X i j.val * u i|)
        (Set.Ici 0) 0

end Audit.A3358s90
