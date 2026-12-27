import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2925s3

abbrev E2 := ℝ × ℝ

noncomputable def EuclideanDist (p q : E2) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

noncomputable def PlaneIsometry (f : E2 → E2) : Prop :=
  Function.Bijective f ∧
    ∀ p q : E2, EuclideanDist (f p) (f q) = EuclideanDist p q

noncomputable def IsEll3 (p q r : E2) : Prop :=
  q.1 - p.1 = r.1 - q.1 ∧
  q.2 - p.2 = r.2 - q.2 ∧
  EuclideanDist p q = 1

noncomputable def NoMonoEll3 (c : E2 → Bool) : Prop :=
  ¬ ∃ p q r : E2, IsEll3 p q r ∧ c p = c q ∧ c q = c r

noncomputable def scale : ℝ := 1 / Real.sqrt 3

noncomputable def hexU : E2 := (scale, 0)

noncomputable def hexV : E2 := (scale / 2, scale * Real.sqrt 3 / 2)

noncomputable def hexPoint (m n : ℤ) : E2 :=
  ((m : ℝ) * hexU.1 + (n : ℝ) * hexV.1,
   (m : ℝ) * hexU.2 + (n : ℝ) * hexV.2)

noncomputable def HexGrid : Set E2 :=
  {x : E2 | ∃ m n : ℤ, x = hexPoint m n}

noncomputable def IsHexGrid (H : Set E2) : Prop :=
  ∃ f : E2 → E2, PlaneIsometry f ∧
    ∀ y : E2, y ∈ H ↔ ∃ x : E2, x ∈ HexGrid ∧ y = f x

noncomputable def claim_1 : Prop :=
  ∀ (H : Set E2) (c d : E2 → Bool),
    IsHexGrid H →
    NoMonoEll3 c →
    NoMonoEll3 d →
    ∃ f : E2 → E2,
      PlaneIsometry f ∧
      (∀ x : E2, x ∈ H ↔ f x ∈ H) ∧
      (∀ x : E2, x ∈ H → d (f x) = c x)

end Audit.A2925s3
