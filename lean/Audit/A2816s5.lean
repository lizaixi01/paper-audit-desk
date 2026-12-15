import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2816s5

universe u

def ChartConvex (P : Type u) [TopologicalSpace P] [AddCommGroup P] [Module ℝ P]
    (C : Set P) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • x + (1 - t) • y ∈ C

def ProjectiveConvex (P : Type u) [TopologicalSpace P] [AddCommGroup P] [Module ℝ P]
    (C : Set P) : Prop :=
  ∃ H : Set P, ChartConvex P C

def claim_1 : Prop :=
  ∀ (P : Type u) [TopologicalSpace P] [AddCommGroup P] [Module ℝ P]
    (convexHull : Set P → Set P → Set P)
    (hyperplane : P → Set P),
    (∀ (L : Set P), IsClosed L → IsConnected L →
      ∀ H H' : Set P, H ≠ H' → Disjoint H L → Disjoint H' L →
        convexHull H L = convexHull H' L) ∧
    (∀ L : Set P, IsClosed L → IsConnected L →
      IsPreconnected (⋃ z ∈ L, hyperplane z)ᶜ ∧
      ProjectiveConvex P (⋃ z ∈ L, hyperplane z)ᶜ)

end Audit.A2816s5
