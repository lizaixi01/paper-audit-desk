import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3696s1

noncomputable def coeffNorm {J : Type} [Fintype J] (c : J → ℝ) (T : Finset J) : ℝ :=
  Real.sqrt (∑ j ∈ T, c j * c j)

noncomputable def combination {J : Type} {p : ℕ} [Fintype J]
    (F : J → Fin p → ℝ) (c : J → ℝ) (T : Finset J) : Fin p → ℝ :=
  fun i => ∑ j ∈ T, c j * F j i

noncomputable def combinationInner {J : Type} {p : ℕ} [Fintype J]
    (F : J → Fin p → ℝ) (c c' : J → ℝ) (T T' : Finset J) : ℝ :=
  ∑ i, combination F c T i * combination F c' T' i

def RestrictedIsometryBounds {J : Type} {p : ℕ} [Fintype J]
    (F : J → Fin p → ℝ) (δ : ℕ → ℝ) : Prop :=
  ∀ S : ℕ, 1 ≤ S → S ≤ Fintype.card J →
    ∀ T : Finset J, T.card ≤ S →
      ∀ c : J → ℝ,
        (1 - δ S) * (∑ j ∈ T, c j * c j) ≤
          ∑ i, combination F c T i * combination F c T i ∧
        ∑ i, combination F c T i * combination F c T i ≤
          (1 + δ S) * (∑ j ∈ T, c j * c j)

def RestrictedOrthogonalityBounds {J : Type} {p : ℕ} [Fintype J]
    (F : J → Fin p → ℝ) (θ : ℕ → ℕ → ℝ) : Prop :=
  ∀ S S' : ℕ, S + S' ≤ Fintype.card J →
    ∀ T T' : Finset J, Disjoint T T' → T.card ≤ S → T'.card ≤ S' →
      ∀ c c' : J → ℝ,
        |combinationInner F c c' T T'| ≤
          θ S S' * coeffNorm c T * coeffNorm c' T'

def claim_1 : Prop :=
  ∀ (J : Type) (p : ℕ) [Fintype J]
    (F : J → Fin p → ℝ) (δ : ℕ → ℝ) (θ : ℕ → ℕ → ℝ),
    RestrictedIsometryBounds F δ →
    RestrictedOrthogonalityBounds F θ →
    ∀ S S' : ℕ, S + S' ≤ Fintype.card J →
      θ S S' ≤ δ (S + S') ∧
        δ (S + S') ≤ θ S S' + max (δ S) (δ S')

end Audit.A3696s1
