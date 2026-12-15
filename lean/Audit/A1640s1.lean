import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s1

def isVertex {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) (v : E) : Prop :=
  v ∈ S ∧ ∀ x y, x ∈ S → y ∈ S → v = (1/2 : ℝ) • x + (1/2 : ℝ) • y → x = v ∧ y = v

def claim_1 : Prop :=
  ∀ n : ℕ, n ≥ 1 →
    ∀ (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E],
    ∀ (p : E) (Ω : Set E) (𝒟 : Set E),
    ¬ isVertex Ω p ∧ p ∈ interior (convexHull ℝ 𝒟)

end Audit.A1640s1
