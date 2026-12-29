import Mathlib
import Audit.A10234
import Audit.A10234s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s25

open Audit.A10234 Audit.A10234s25 MeasureTheory

private theorem centerId {n : ℕ} (hn : 0 < n) (a b : Fin n → ℂ) (x y : ℂ) :
    ca (fun k => a k * b k) - ca a * ca b =
    ca (fun k => (a k-x)*(b k-y)) - ca (fun k => a k-x) * ca (fun k => b k-y) := by
  have ne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [ca,sub_mul,mul_sub,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum]
  field_simp
  ring

private theorem matchXi {p q n : ℕ} (hn : 0 < n)
    (μ : Measure ((Fin p → ℝ) × (Fin q → ℝ))) (z : Fin n → (Fin p → ℝ) × (Fin q → ℝ))
    (t : Fin p → ℝ) (s : Fin q → ℝ) : xiTerm z t s = meanUV μ z t s - meanUmeanV μ z t s := by
  let a := fun k => Complex.exp (Complex.I * (scalarProd t (z k).1 : ℂ))
  let b := fun k => Complex.exp (Complex.I * (scalarProd s (z k).2 : ℂ))
  simp only [xiTerm,Complex.exp_add]
  exact centerId hn a b (charFunX μ t) (charFunY μ s)

private theorem boundId {p q n : ℕ}
    (μ : Measure ((Fin p → ℝ) × (Fin q → ℝ))) (z : Fin n → (Fin p → ℝ) × (Fin q → ℝ))
    (t : Fin p → ℝ) (s : Fin q → ℝ) :
    boundTerm μ z t s = 4*meanSq (uTerm μ z t)*meanSq (vTerm μ z s) := by
  simp only [boundTerm,meanSq,avg,Complex.normSq_eq_norm_sq]
  ring

private theorem pairCase (h : Audit.A10234s25.claim_1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1 ≤ 2*(1-t)^2 + 2*t^2 := by
  let Z := (Fin 1 → ℝ) × (Fin 1 → ℝ)
  let l := (1-t)/2
  let r := (1+t)/2
  have hl : 0 ≤ l := by unfold l;linarith
  have hr : 0 ≤ r := by unfold r;linarith
  have hp : l+r=1 := by unfold l r;ring
  let c : Z := (fun _ => 0, fun _ => 0)
  let d : Z := (fun _ => 0, fun _ => Real.pi)
  let μ : Measure Z := ENNReal.ofReal l • Measure.dirac c + ENNReal.ofReal r • Measure.dirac d
  have prob : IsProbabilityMeasure μ := by
    constructor
    simp [μ,← ENNReal.ofReal_add hl hr,hp]
  have ig {E : Type} [NormedAddCommGroup E] (f : Z → E) : Integrable f μ :=
    ((integrable_dirac (f:=f) (a:=c) (by finiteness)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (f:=f) (a:=d) (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
  have integ (f : Z → ℂ) : (∫ z, f z ∂μ) = (l:ℂ)*f c+(r:ℂ)*f d := by
    unfold μ
    rw [integral_add_measure ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac,
      ENNReal.toReal_ofReal hl,ENNReal.toReal_ofReal hr,Complex.real_smul,Complex.real_smul]
  let w := fun _ : Fin 1 => (1:ℝ)
  let z : Fin 2 → Z := ![c,(fun _ => Real.pi,fun _ => Real.pi)]
  have u : charFunX μ w = 1 := by
    unfold charFunX
    rw [integ]
    simp [c,d,w,scalarProd,← Complex.ofReal_add,hp]
  have q : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
    rw [mul_comm,Complex.exp_pi_mul_I]
  have v : charFunY μ w = -(t:ℂ) := by
    unfold charFunY
    rw [integ]
    simp [c,d,w,scalarProd,q]
    unfold l r
    push_cast
    ring
  have a : meanUV μ z w w = (↑(1-t):ℂ) := by
    simp [meanUV,Fin.sum_univ_two,uTerm,vTerm,u,v,z,c,w,scalarProd,q]
    <;> ring
  have b : meanUmeanV μ z w w = (↑(-t):ℂ) := by
    simp [meanUmeanV,Fin.sum_univ_two,uTerm,vTerm,u,v,z,c,w,scalarProd,q]
    <;> ring
  have hh := (h 1 1 one_pos one_pos 2 (by decide) μ prob (ig _) (ig _) z w w).1
  rw [matchXi (by decide) μ,a,b,← Complex.ofReal_sub,Complex.normSq_ofReal,Complex.normSq_ofReal,
    Complex.normSq_ofReal] at hh
  linarith only [hh]

private theorem triangleCase (h : Audit.A10234s25.claim_1) (a b : ℂ) :
    ‖a-b‖^2 ≤ 2*‖a‖^2 + 2*‖b‖^2 := by
  have w := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  refine w.trans ?_
  let s := ‖a‖+‖b‖
  rcases (add_nonneg (norm_nonneg a) (norm_nonneg b)).eq_or_lt with e|e
  · rw [← e,zero_pow (by decide : 2 ≠ 0)]; positivity
  have hs : 0 < s := e
  have g := pairCase h (t:=‖b‖/s) (by positivity)
    ((div_le_iff₀ hs).mpr (by unfold s;linarith [norm_nonneg a]))
  rw [show 1-‖b‖/s = ‖a‖/s from by rw [sub_div' hs.ne'];unfold s;ring] at g
  rw [div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,← add_div] at g
  simpa only [one_mul] using (le_div_iff₀ (sq_pos_of_pos hs)).mp g

private theorem caBound {n : ℕ} (u v : Fin n → ℂ) :
    ‖ca (fun i => u i * v i)‖^2 ≤ meanSq u * meanSq v := by
  have g := norm_sum_le Finset.univ (fun i => u i * v i)
  simp only [norm_mul] at g
  have i := (pow_le_pow_left₀ (norm_nonneg _) g 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖u j‖) (fun j => ‖v j‖))
  simp only [ca,meanSq,avg,norm_div,Complex.norm_natCast,div_pow,div_mul_div_comm]
  rw [← sq]
  exact div_le_div_of_nonneg_right i (sq_nonneg _)

private theorem meanBound {n : ℕ} (hn : 0 < n) (u : Fin n → ℂ) :
    ‖ca u‖^2 ≤ meanSq u := by
  have unit : meanSq (fun _ : Fin n => 1) = 1 := by
    simp [meanSq,avg,hn.ne']
  simpa only [mul_one,unit] using caBound u (fun _ => 1)

theorem solution : Audit.A10234.claim_25 ↔ Audit.A10234s25.claim_1 := by
  constructor
  · intro h p q _ _ n hn μ _ _ _ z t s
    rw [matchXi hn μ,boundId]
    simp only [Complex.normSq_eq_norm_sq]
    exact h n hn (uTerm μ z t) (vTerm μ z s)
  · intro h n hn u v a b
    refine ⟨triangleCase h a b,?_⟩
    have w : 0 ≤ meanSq u := by unfold meanSq avg;positivity
    have a2 : ‖a‖^2 ≤ meanSq u * meanSq v := caBound _ _
    have b2 : ‖b‖^2 ≤ meanSq u * meanSq v := by
      rw [show b = ca u * ca v from rfl,norm_mul,mul_pow]
      exact mul_le_mul (meanBound hn u) (meanBound hn v) (sq_nonneg _) w
    linarith only [a2,b2]

end Sub.S10234s25
