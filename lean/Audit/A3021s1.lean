import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3021s1

def IsSimpleLie (G : Type*) [AddCommGroup G] [Module ℂ G] [LieRing G] [LieAlgebra ℂ G] : Prop :=
  ∀ I : LieIdeal ℂ G, I = ⊥ ∨ I = ⊤

def IsCartanSubalgebra (G : Type*) [AddCommGroup G] [Module ℂ G] [LieRing G] [LieAlgebra ℂ G]
    (h : LieSubalgebra ℂ G) : Prop :=
  (∀ x y : G, x ∈ h → y ∈ h → ⁅x, y⁆ = 0) ∧
  (∀ x : G, (∀ y : G, y ∈ h → ⁅x, y⁆ ∈ h) → x ∈ h)

def claim_1 : Prop :=
  ∀ (G : Type*) [AddCommGroup G] [Module ℂ G] [LieRing G] [LieAlgebra ℂ G]
    [FiniteDimensional ℂ G],
    IsSimpleLie G →
    ∀ (h : LieSubalgebra ℂ G), IsCartanSubalgebra G h →
    ∀ (B : G →ₗ[ℂ] G →ₗ[ℂ] ℂ),
      (∀ x y : G, B x y = B y x) →
      (∀ x : G, (∀ y : G, B x y = 0) → x = 0) →
      (∀ x y z : G, B ⁅x, y⁆ z = B x ⁅y, z⁆) →
    ∀ θ : G, B θ θ = 2 →
    ∀ (I : Type*) (hh ee ff : I → G),
      (∀ K : LieSubalgebra ℂ G, (∀ i : I, hh i ∈ K) → (∀ i : I, ee i ∈ K) → (∀ i : I, ff i ∈ K) → K = ⊤) →
    ∀ (ω₀ : G → G),
      (∀ (a b : ℂ) (x y : G), ω₀ (a • x + b • y) =
        (starRingEnd ℂ) a • ω₀ x + (starRingEnd ℂ) b • ω₀ y) →
      (∀ x : G, ω₀ (ω₀ x) = x) →
      (∀ x y : G, ω₀ ⁅x, y⁆ = ⁅ω₀ x, ω₀ y⁆) →
      (∀ i : I, ω₀ (ee i) = - ff i) →
      (∀ i : I, ω₀ (ff i) = - ee i) →
      (∀ i : I, ω₀ (hh i) = - hh i) →
    ∀ x y : G, (starRingEnd ℂ) (B (ω₀ x) (ω₀ y)) = B x y

end Audit.A3021s1
