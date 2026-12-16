import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s9

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Classical

abbrev V (d : ℕ) := Fin d → ℝ
abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {d : ℕ}

noncomputable def sz2 (p : V d) := ∑ j, (p j)^2

noncomputable def total2 (U : M d) (v : V d) := (∑ i, ∑ j, (U i j)^2) + sz2 v

noncomputable def lin (H : M d) (p : V d) (k : Fin d) (U : M d) (v : V d) : ℝ :=
  ((H⁻¹).mulVec (U.mulVec ((H⁻¹).mulVec p))) k - ((H⁻¹).mulVec v) k

noncomputable def psi (H : M d) (p : V d) (k : Fin d) (U : M d) (v : V d) :=
  ((H⁻¹).mulVec p) k - (((U + H)⁻¹).mulVec (v + p)) k

def claim_1 : Prop :=
  ∀ {d : ℕ} (H : M d) (p : V d) (k : Fin d) (a : ℝ), 0 < a →
    (H - a • (1 : M d)).PosSemidef →
    ∃ l : (M d × V d) →ₗ[ℝ] ℝ,
      (∀ U v, l (U,v) = lin H p k U v) ∧
      ∀ (U : M d) (v : V d), total2 U v ≤ a^2 / 4 →
        |psi H p k U v - l (U,v)| ≤ (a + 2 * Real.sqrt (sz2 p)) / a^3 * total2 U v

end Audit.A4535s9
