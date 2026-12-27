import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2924s7

noncomputable def a_seq (t : ℕ) : ℝ :=
  1 / Real.sqrt (t : ℝ)

noncomputable def b_seq (t : ℕ) : ℝ :=
  a_seq t * ∑ i ∈ Finset.Icc 1 t, a_seq i

noncomputable def c_seq (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, (a_seq i) ^ 2

def claim_1 : Prop :=
  (∃ L : ℝ, Filter.Tendsto b_seq Filter.atTop (nhds L)) ∧
    Filter.Tendsto c_seq Filter.atTop Filter.atTop

end Audit.A2924s7
