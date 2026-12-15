import Audit.A3917
import Audit.A3917s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4145

open Audit.A3917 Audit.A3917s33
open scoped Classical
open Finset

open Complex Filter
open scoped Topology

theorem sameGamma (l : ℝ) (s : ℂ) : degGamma l s = dgamma l s := by
  unfold degGamma dgamma param
  rw [mul_assoc]

noncomputable def expo (l : ℝ) (s : ℂ) : ℂ :=
  (l:ℂ)^(-s) * (l:ℂ)^(-s)

noncomputable def paired (l : ℝ) (s : ℂ) : ℂ :=
  Gamma s * Gamma (param l - s) / Gamma (param l)

theorem factor_weight (l : ℝ) (s : ℂ) :
    (l:ℂ)^(-s) * dgamma l s = expo l s * paired l s := by
  unfold dgamma expo paired
  ring

theorem reflected_pair (l : ℝ) (s : ℂ) : paired l (param l - s) = paired l s := by
  rw [paired,paired,sub_sub_cancel,mul_comm]

theorem expo_analytic {l : ℝ} (hl : 0 < l) :
    AnalyticOnNhd ℂ (expo l) Set.univ := by
  intro z _
  have ha : Differentiable ℂ (fun s : ℂ => (l : ℂ)^(-s)) := by
    simp only [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hl.ne')]
    fun_prop
  exact (ha.mul ha).analyticAt z

theorem extend_symmetry {l : ℝ} (hl : good l)
    (h : ∀ s, stripG l s →
      (l:ℂ)^(-s) * dgamma l s = (l:ℂ)^(-(param l-s)) * dgamma l (param l-s)) :
    ∀ s : ℂ, (l:ℂ)^(-s) * dgamma l s =
      (l:ℂ)^(-(param l-s)) * dgamma l (param l-s) := by
  have eqn (s : ℂ) (hs : stripG l s) : expo l s = expo l (param l-s) := by
    have e := h s hs
    rw [factor_weight,factor_weight,reflected_pair] at e
    have hr := strip_reg hs
    have hp : paired l s ≠ 0 :=
      div_ne_zero (mul_ne_zero (reg_gamma hr.1) (reg_gamma hr.2)) (par_gamma_ne hl.1)
    exact mul_right_cancel₀ hp e
  have ha := expo_analytic hl.1
  have hb : AnalyticOnNhd ℂ (fun z : ℂ => expo l (param l - z)) Set.univ :=
    fun z _ => (ha (param l-z) (Set.mem_univ _)).comp
      (analyticAt_const.sub analyticAt_id)
  have ho : IsOpen {z : ℂ | stripG l z} :=
    (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_re).inter
      (isOpen_lt continuous_re continuous_const)
  have hc : stripG l (param l / 2) := by
    have hpos := par_pos hl.1
    unfold stripG
    rw [div_ofNat_re,← p_re]
    constructor <;> linarith
  have ev : expo l =ᶠ[𝓝 (param l / 2)] (fun z => expo l (param l - z)) := by
    filter_upwards [ho.mem_nhds hc] with s hs using eqn s hs
  intro s
  have e := ha.eqOn_of_preconnected_of_eventuallyEq hb
    isPreconnected_univ (Set.mem_univ _) ev (Set.mem_univ s)
  rw [factor_weight,factor_weight,reflected_pair,show expo l s = expo l (param l-s) from e]

theorem solution : Audit.A3917.claim_33 ↔ Audit.A3917s33.claim_1 := by
  constructor
  · intro h l s hl hu hs ht
    rw [sameGamma,sameGamma]
    exact h l ⟨hl,hu⟩ s (strip_reg ⟨hs,ht⟩)
  · intro h l hl s _
    apply extend_symmetry hl _ s
    intro z hz
    rw [← sameGamma,← sameGamma]
    exact h l z hl.1 hl.2 hz.1 hz.2

end Sub.S4145
