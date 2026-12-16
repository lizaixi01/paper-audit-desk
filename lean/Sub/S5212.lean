import Audit.A5179
import Audit.A5179s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5212

open Audit.A5179
open Audit.A5179s2
open Filter Topology

theorem coeff0 : stieltjesCoeff 0 = Real.eulerMascheroniConstant := by
  unfold stieltjesCoeff
  apply Tendsto.limUnder_eq
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
    pow_zero,one_div,Nat.cast_zero,zero_add,pow_one,div_one] using Real.tendsto_harmonic_sub_log

theorem coeff2 : cTwo = c₂ := by rw [cTwo,c₂,coeff0]

theorem coeff3 : cThree = c₃ := by
  rw [cThree,c₃,coeff0]
  rfl

theorem coeff4 : cFour = c₄ := by
  rw [cFour,c₄,coeff0]
  rfl

theorem logPoly (a b c d x : ℝ) : logMain a b c d x = mainTerm a b c d x := by
  unfold logMain mainTerm
  ring

theorem real_trace (n : ℕ) (g : ℂ → ℂ) (a : ℝ) (h : AnalyticAt ℂ g (a : ℂ)) :
    iteratedDeriv n (fun x : ℝ => (g x).re) a = (iteratedDeriv n g a).re := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have e : deriv (fun x : ℝ => (g x).re) =ᶠ[𝓝 a] (fun x : ℝ => (deriv g x).re) := by
      filter_upwards [Complex.continuous_ofReal.continuousAt.eventually h.eventually_analyticAt]
        with x hx
      exact hx.differentiableAt.hasDerivAt.real_of_complex.deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ',e.iteratedDeriv_eq n]
    exact ih (deriv g) h.deriv

theorem h_analytic :
    AnalyticAt ℂ (fun z : ℂ => (riemannZeta (2*z))⁻¹) (↑(1 : ℝ) : ℂ) := by
  let U := {z : ℂ | 1 < (2*z).re}
  have v : IsOpen U := isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_const.mul continuous_id))
  have u : (↑(1 : ℝ) : ℂ) ∈ U := by simp [U]
  refine DifferentiableOn.analyticAt (s := U) (fun z hz => ?_) (v.mem_nhds u)
  have r : 1 < (2*z).re := hz
  have k : 2*z ≠ 1 := by
    intro e
    rw [e,Complex.one_re] at r
    exact (lt_irrefl _ r)
  exact (((differentiableAt_riemannZeta k).comp z
    ((differentiableAt_const (2 : ℂ)).mul (differentiableAt_id))).inv
      (riemannZeta_ne_zero_of_one_lt_re r)).differentiableWithinAt

theorem jets (n : ℕ) : Audit.A5179.hDer n = Audit.A5179s2.hDer n := by
  have e := real_trace n _ 1 h_analytic
  rw [Complex.ofReal_one] at e
  exact e

theorem solution : Audit.A5179.claim_2 ↔ Audit.A5179s2.claim_1 := by
  unfold Audit.A5179.claim_2 Audit.A5179s2.claim_1
  have e : (9.73 : ℝ) = 973/100 := by norm_num
  have v : (0.73 : ℝ) = 73/100 := by norm_num
  simp only [logPoly,dTwo,dThree,dFour,coeff2,coeff3,coeff4,e,v,jets]
  rfl

end Sub.S5212
