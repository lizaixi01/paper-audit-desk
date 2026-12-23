import Audit.A8702
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9190

open Audit.A8702

theorem geoMass36 (r : ℕ) :
    HasSum (fun k : ℕ => mass26 k * (k:ℝ)^r)
      ((1/2 : ℝ) * ∑ j ∈ Finset.range (r+1+1),
        (Nat.stirlingSecond (r+1) j : ℝ) * j.factorial * (1/2 : ℝ)^j /
          (1 - (1/2 : ℝ))^(j+1)) := by
  have h := (hasSum_pow_mul_geometric_of_norm_lt_one (r+1)
    (r := (1/2 : ℝ)) (by norm_num [Real.norm_eq_abs])).mul_left (1/2 : ℝ)
  have eq : (fun k : ℕ => mass26 k * (k:ℝ)^r) =
      (fun k : ℕ => (1/2 : ℝ) * ((k:ℝ)^(r+1) * (1/2 : ℝ)^k)) := by
    funext k
    rw [mass26, pow_succ, pow_succ, div_pow, one_pow]
    ring
  rw [eq]
  exact h

theorem momentSum36 : HasSum (fun k : ℕ => mass26 k * (k:ℝ)^2) 13 := by
  have h := geoMass36 2
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial] at h
  exact h

open Audit.A8702 Filter Topology

-- Theorem 3.8 (v1) states that the limiting variance is 2.
-- Its moment convergence and mass function force second moment 13,
-- hence variance 13 - 3^2 = 4. This refutes the conjunction.
theorem refute_claim_10 : ¬ Audit.A8702.claim_10 := by
  rintro ⟨_, _, hm, _, hmean, hvar, _⟩
  obtain ⟨m, hs, ht⟩ := hm 2
  have he : m = 13 := hs.unique momentSum36
  have hv := tendsto_nhds_unique (ht.sub (hmean.pow 2)) hvar
  rw [he] at hv
  norm_num at hv

end Sub.S9190
