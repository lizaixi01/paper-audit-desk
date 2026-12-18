import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Constructions

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s53

/-- A t-norm on the unit interval [0, 1] (Section 1 of arXiv:2601.07146v1). -/
def IsTNormUnit (T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) : Prop :=
  (∀ x : Set.Icc (0 : ℝ) 1, T ⟨1, zero_le_one, le_rfl⟩ x = x) ∧
  (∀ x y z : Set.Icc (0 : ℝ) 1, y.1 ≤ z.1 → (T x y).1 ≤ (T x z).1) ∧
  (∀ x y : Set.Icc (0 : ℝ) 1, T x y = T y x) ∧
  (∀ x y z : Set.Icc (0 : ℝ) 1, T (T x y) z = T x (T y z))

/-- Section 1 compact semigroup statement of arXiv:2601.07146v1:
Every t-norm on the compact unit interval [0, 1] makes ([0, 1], T) a compact topological semigroup,
in particular T : [0, 1] × [0, 1] → [0, 1] is continuous. -/
def claim_1 : Prop :=
  ∀ T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
    IsTNormUnit T →
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => T p.1 p.2)

end Audit.A4765s53
