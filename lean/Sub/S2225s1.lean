import Mathlib
import Audit.A2225
import Audit.A2225s1

set_option autoImplicit false

namespace Sub.S2225s1

theorem solution : Audit.A2225.claim_1 ↔ Audit.A2225s1.claim_1 := by
  constructor
  · intro h
    exact absurd h Audit.A2225.refute_claim_1
  · intro h
    exfalso
    have hcon := h 2 2 (by norm_num) (by norm_num) (fun _ => 6) (fun _ => 0) (fun _ => 1)
      (by intro n; norm_num)
      (by
        refine Asymptotics.IsBigO.of_bound (c := 0) ?_
        filter_upwards with n
        simp)
      (by
        refine Asymptotics.IsBigO.of_bound (c := 1) ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        simp only [Nat.cast_one, norm_one, one_mul, Real.norm_eq_abs, abs_one]
        rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
        exact Real.one_le_rpow hn1 (by norm_num))
    have hbad := hcon.1 0
    norm_num at hbad

end Sub.S2225s1
