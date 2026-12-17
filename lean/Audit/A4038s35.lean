import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4038s35

private abbrev Observations (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def joinSizes {m : ℕ} (active : Finset (Fin m)) (c a : Fin m → ℝ)
    (C A : ℝ) : Set ℝ :=
  {γ | 0 < γ ∧ ∃ j ∉ active,
    (A - a j ≠ 0 ∧ γ = (C - c j) / (A - a j)) ∨
    (A + a j ≠ 0 ∧ γ = (C + c j) / (A + a j))}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n m : ℕ) (X : Fin m → Observations n)
    (y previous ordinary u : Observations n) (active : Finset (Fin m))
    (sign : Fin m → ℝ) (C A : ℝ),
    LinearIndependent ℝ X → active.Nonempty →
    (∑ i : Fin n, y i) = 0 →
    (∀ j, (∑ i : Fin n, X j i) = 0 ∧ ‖X j‖ = 1) →
    let V := Submodule.span ℝ (X '' (active : Set (Fin m)))
    let c := fun j => inner ℝ (X j) (y - previous)
    let a := fun j => inner ℝ (X j) u
    (∀ j, |c j| ≤ C ∧ (j ∈ active ↔ |c j| = C)) →
    (∀ j ∈ active, (sign j = 1 ∨ sign j = -1) ∧ sign j * c j = C ∧ sign j * a j = A) →
    0 < A → previous ∈ V → ordinary ∈ V → u ∈ V → ‖u‖ = 1 →
    (∀ v ∈ V, inner ℝ (y - ordinary) v = 0) →
    let γOLS := C / A
    (active ≠ Finset.univ → ∀ γ, IsLeast (joinSizes active c a C A) γ →
      γ < γOLS ∧ ‖γ • u‖ < ‖ordinary - previous‖) ∧
    (active = Finset.univ → previous + γOLS • u = ordinary)

end Audit.A4038s35
