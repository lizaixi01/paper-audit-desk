import Mathlib
import Audit.A3728
import Audit.A3728s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3728s15

open Audit.A3728 Audit.A3728s15
open scoped Topology

private theorem move_right (f : ℝ → ℝ) (L : ℝ) (hf : Continuous f) (hx : 0 < f L) :
    ∃ r : ℝ, L < r ∧ 0 < f r := by
  have h : ∀ᶠ r in 𝓝 L, 0 < f r :=
    continuousAt_const.eventually_lt hf.continuousAt hx
  have h₁ : ∀ᶠ r in 𝓝[>] L, L < r := self_mem_nhdsWithin
  exact (h₁.and (h.filter_mono nhdsWithin_le_nhds)).exists

theorem solution : Audit.A3728.claim_15 ↔ Audit.A3728s15.claim_1 := by
  constructor
  · intro h μ L m γ B K _ hl hm hb hg ht hB hk hr
    exact h L m μ γ B K hl.le hm hb hg ht hB hk hr
  · intro h L m μ γ B K hl hm hb hg ht hB hk hr
    have hc : Continuous (fun r => fedRho r m μ γ B K) := by
      simp only [fedRho,div_eq_mul_inv]
      fun_prop
    obtain ⟨r,hr',hpos⟩ := move_right _ L hc hr
    exact h μ r m γ B K (by linarith) (hl.trans_lt hr') hm hb hg ht hB hk hpos

end Sub.S3728s15
