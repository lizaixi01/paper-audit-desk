import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535s9

abbrev Mat9 (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev Vec9 (d : ℕ) := Fin d → ℝ

noncomputable def lengthSq9 {d : ℕ} (v : Vec9 d) : ℝ :=
  ∑ a, (v a) ^ 2

noncomputable def jointSq9 {d : ℕ} (U : Mat9 d) (v : Vec9 d) : ℝ :=
  (∑ a, ∑ b, (U a b) ^ 2) + lengthSq9 v

noncomputable def psi9 {d : ℕ} (H : Mat9 d) (p : Vec9 d) (k : Fin d)
    (U : Mat9 d) (v : Vec9 d) : ℝ :=
  H⁻¹.mulVec p k - (U + H)⁻¹.mulVec (v + p) k

def claim_1 : Prop :=
  ∀ (d : ℕ) (H : Mat9 d) (p : Vec9 d) (lam : ℝ) (k : Fin d),
    0 < lam →
    (∀ x : Vec9 d, lam * lengthSq9 x ≤ ∑ a, x a * H.mulVec x a) →
    ∃ ell : (Mat9 d × Vec9 d) →ₗ[ℝ] ℝ,
      (∀ (U : Mat9 d) (v : Vec9 d),
        ell (U, v) = H⁻¹.mulVec (U.mulVec (H⁻¹.mulVec p)) k - H⁻¹.mulVec v k) ∧
      ∀ (U : Mat9 d) (v : Vec9 d), jointSq9 U v ≤ lam ^ 2 / 4 →
        |psi9 H p k U v - ell (U, v)| ≤
          ((lam + 2 * Real.sqrt (lengthSq9 p)) / lam ^ 3) * jointSq9 U v

end Audit.A4535s9
