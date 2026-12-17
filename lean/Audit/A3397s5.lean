import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3397s5

open scoped RealInnerProductSpace

abbrev Coefficients (n : ℕ) := EuclideanSpace ℝ (Fin n)

def supported {m : ℕ} (c : Coefficients m) (T : Finset (Fin m)) : Prop :=
  ∀ i, i ∉ T → c i = 0

def isometryBounds {m p : ℕ} (F : Coefficients m →ₗ[ℝ] Coefficients p)
    (S : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ (T : Finset (Fin m)) (c : Coefficients m),
    T.card ≤ S → supported c T →
    (1 - δ) * ‖c‖ ^ 2 ≤ ‖F c‖ ^ 2 ∧ ‖F c‖ ^ 2 ≤ (1 + δ) * ‖c‖ ^ 2

def orthogonalityBounds {m p : ℕ} (F : Coefficients m →ₗ[ℝ] Coefficients p)
    (S S' : ℕ) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ ∀ (T E : Finset (Fin m)) (c e : Coefficients m),
    Disjoint E T → T.card ≤ S → E.card ≤ S' → supported c T → supported e E →
    |⟪F c, F e⟫| ≤ θ * ‖c‖ * ‖e‖

noncomputable def matrixColumn {m p : ℕ} (F : Coefficients m →ₗ[ℝ] Coefficients p)
    (j : Fin m) : Coefficients p :=
  F (EuclideanSpace.single j 1)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∃ bound : ℝ → ℝ, ∀ (m p S S' : ℕ) (F : Coefficients m →ₗ[ℝ] Coefficients p)
    (δ θ₁ θ₂ : ℝ),
    1 ≤ S → 1 ≤ S' → S + S' ≤ m → 2 * S ≤ m → δ < 1 →
    IsLeast {r | isometryBounds F S r} δ →
    IsLeast {r | orthogonalityBounds F S S r} θ₁ →
    IsLeast {r | orthogonalityBounds F S S' r} θ₂ →
    0 < bound δ ∧ ∀ (T : Finset (Fin m)) (c : Coefficients m),
      supported c T → T.card ≤ S →
      ∃ (w : Coefficients p) (E : Finset (Fin m)),
        (∀ j ∈ T, ⟪w, matrixColumn F j⟫ = c j) ∧
        Disjoint E T ∧ E.card ≤ S' ∧
        (∀ j, j ∉ T → j ∉ E →
          |⟪w, matrixColumn F j⟫| ≤ θ₂ / ((1 - δ) * Real.sqrt S') * ‖c‖) ∧
        Real.sqrt (∑ j ∈ E, |⟪w, matrixColumn F j⟫| ^ 2) ≤ θ₁ / (1 - δ) * ‖c‖ ∧
        ‖w‖ ≤ bound δ * ‖c‖

end Audit.A3397s5
