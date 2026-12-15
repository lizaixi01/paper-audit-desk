import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s26

universe u

def FamilyBounded {X : Type u} (d : X → X → ℝ) {I : Type u}
    (U : I → Set X) : Prop :=
  ∃ C : ℝ, ∀ j (x y : X), x ∈ U j → y ∈ U j → d x y ≤ C

def Exact {X : Type u} (d : X → X → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ∃ I : Type u, ∃ U : I → Set X,
      (∀ x, ∃ j, x ∈ U j) ∧
      FamilyBounded d U ∧
      ∃ ψ : I → X → ℝ,
        (∀ j x, 0 ≤ ψ j x) ∧
        (∀ j x, ψ j x ≤ 1) ∧
        (∀ j x, x ∉ U j → ψ j x = 0) ∧
        (∀ x, ∑' j, ψ j x = 1) ∧
        ∀ x y, d x y ≤ R →
          ∑' j, |ψ j x - ψ j y| ≤ ε

def DGEquiExact {X : Type u} (d : X → X → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ∃ I : Type u, ∃ J : Type u, ∃ e : I ≃ J,
      ∃ U : J → Set X,
        (∀ x, ∃ j, x ∈ U j) ∧
        FamilyBounded d U ∧
        ∃ ψ : I → X → ℝ,
          (∀ j x, 0 ≤ ψ j x) ∧
          (∀ j x, ψ j x ≤ 1) ∧
          (∀ j x, x ∉ U (e j) → ψ j x = 0) ∧
          (∀ x, ∑' j, ψ j x = 1) ∧
          ∀ x y, d x y ≤ R →
            ∑' j, |ψ j x - ψ j y| ≤ ε

def claim_1 : Prop :=
  ∀ (X : Type u) (d : X → X → ℝ), Exact d ↔ DGEquiExact d

end Audit.A3637s26
