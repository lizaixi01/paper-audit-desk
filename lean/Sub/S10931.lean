import Mathlib
import Audit.A8731

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10931

open Audit.A8731

theorem prove_claim_10 : Audit.A8731.claim_10 := by
  intro x x₀ pos low hx
  let f := fun t : ℝ => -(t-1) + (t-1)^2 / (2*x₀) + Real.log t
  let slope := fun t : ℝ => (t-1) * (1/x₀ - 1/t)
  have deriv (t : ℝ) (ht : x₀ ≤ t) : HasDerivAt f (slope t) t := by
    have tp := pos.trans_le ht
    have a := (hasDerivAt_id' t).sub_const 1
    have d := (a.neg.add ((a.pow 2).div_const (2*x₀))).add (Real.hasDerivAt_log tp.ne')
    have e : slope t =
        -1 + ((↑(2:ℕ):ℝ) * (t-1) ^ (2-1:ℕ) * 1) / (2*x₀) + t⁻¹ := by
      unfold slope
      norm_num
      field_simp
      ring
    rw [e]
    exact d
  have mvt (a b : ℝ) (ha : x₀ ≤ a) (lt : a < b) :
      ∃ t ∈ Set.Ioo a b, slope t * (b-a) = f b - f a := by
    have c : ContinuousOn f (Set.Icc a b) :=
      fun t ht => (deriv t (ha.trans ht.1)).continuousAt.continuousWithinAt
    obtain ⟨t,h,e⟩ := exists_hasDerivAt_eq_slope f slope lt c
      (fun t ht => deriv t (ha.trans ht.1.le))
    exact ⟨t,h,(eq_div_iff (sub_pos.mpr lt).ne').mp e⟩
  have min : f 1 ≤ f x := by
    rcases lt_trichotomy x 1 with lt|eq|gt
    · obtain ⟨t,⟨l,r⟩,e⟩ := mvt x 1 hx lt
      have sign : slope t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr r.le)
        (sub_nonneg.mpr (one_div_le_one_div_of_le pos (hx.trans l.le)))
      exact sub_nonpos.mp (e ▸ mul_nonpos_of_nonpos_of_nonneg sign (sub_nonneg.mpr lt.le))
    · exact (congrArg f eq.symm).le
    obtain ⟨t,⟨l,_⟩,e⟩ := mvt 1 x low.le gt
    have sign : 0 ≤ slope t := mul_nonneg (sub_nonneg.mpr l.le)
      (sub_nonneg.mpr (one_div_le_one_div_of_le pos (low.trans l).le))
    exact sub_nonneg.mp (e ▸ mul_nonneg sign (sub_nonneg.mpr gt.le))
  have base : f 1 = 0 := by simp [f]
  rw [base] at min
  unfold f at min
  linarith only [min]

end Sub.S10931
