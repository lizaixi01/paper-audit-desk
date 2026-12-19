import Mathlib
import Audit.A1879

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8148

open Audit.A1879

theorem prove_claim_1 : Audit.A1879.claim_1 := by
  unfold claim_1 spectralRow
  decide

private lemma short_only (v k μ r : ℤ)
    (hk : 0 < k+3) (hv : v < 8*(k+3))
    (h₁ : (r+3)+μ < k+3) (h₂ : 2*(r+3)+4*μ < 2*(k+3)) :
    shortNorm v k μ r := by
  intro Q t hq hQ ht hsize hpar hsign
  have hbound : t^2 < 8*Q := by
    apply lt_of_mul_lt_mul_left _ hk.le
    exact lt_of_le_of_lt hsize (by nlinarith [mul_lt_mul_of_pos_right hv hq])
  have ht' : t ≤ 3 := by nlinarith
  interval_cases Q <;> interval_cases t <;> norm_num at hsign hbound <;> omega

theorem prove_claim_2 : Audit.A1879.claim_2 := by
  exact ⟨short_only 375 102 21 27 (by decide) (by decide) (by decide) (by decide),
    short_only 441 88 13 25 (by decide) (by decide) (by decide) (by decide),
    short_only 575 112 16 32 (by decide) (by decide) (by decide) (by decide)⟩

end Sub.S8148
