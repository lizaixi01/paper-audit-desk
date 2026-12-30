import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10905s11

open Finset
open scoped Classical

-- [REPAIR] Lemma 40, p.40. The point is feasible for (155) as used in (162), and the dimension is positive. The tangent space is the orthogonal complement in (164).
-- [REPAIR] We take the last display in (158). Its overall sign does not affect the norm. For curvature we use (159), resolving the sign inconsistency on the first line of (164).
-- Formula (160) fixes the strict coordinate cutoff. Its delta parameter is not used in this lemma.
def claim_1 : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ x : Fin d → ℝ,
    (∑ i, x i ^ 2) = 1 →
    let eps0 := 1 / (10 * (d : ℝ)) ^ 4
    let q := ∑ i, x i ^ 4
    Real.sqrt (∑ i, (4 * ((x i ^ 2 - q) * x i)) ^ 2) ≤ 4 * eps0 ^ 2 →
    2 ≤ (univ.filter (fun i => eps0 < |x i|)).card →
    ∃ v : Fin d → ℝ, (∑ i, v i * x i) = 0 ∧ (∑ i, v i ^ 2) = 1 ∧
      ∑ i, (-12 * x i ^ 2 + 4 * q) * v i ^ 2 ≤ -7 / (d : ℝ)

end Audit.A10905s11
