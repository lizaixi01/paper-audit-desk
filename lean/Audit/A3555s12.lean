import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s12

/-- The closed ray emanating from `q` in direction `v`. -/
def rayFrom (q v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ x = q + t • v}

/-- The segment (convex hull) of `S` meets the ray from `q` in direction `v`. -/
def meetsRay (q v : ℝ × ℝ) (S : Finset (ℝ × ℝ)) : Prop :=
  (rayFrom q v ∩ convexHull ℝ (S : Set (ℝ × ℝ))).Nonempty

def claim_1 : Prop :=
  ∀ (n : ℕ) (P : Finset (ℝ × ℝ)), P.card = n →
    ∃ q : ℝ × ℝ, ∀ v : ℝ × ℝ, v ≠ 0 →
      ∃ T : Finset (Finset (ℝ × ℝ)),
        T ⊆ P.powersetCard 2 ∧
        (n : ℝ) ^ 2 / 9 ≤ (T.card : ℝ) ∧
        ∀ S ∈ T, meetsRay q v S

end Audit.A3555s12
