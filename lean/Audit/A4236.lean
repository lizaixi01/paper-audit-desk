import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4236

open Real

def claim_1 : Prop :=
  ∀ (f : ℝ → ℝ) (a b c : ℝ), a < b → b < c →
    ContinuousOn f (Set.Icc a c) → DifferentiableOn ℝ f (Set.Ioo a c) →
    f a = f b → f b = f c →
    ∃ u v : ℝ, a < u ∧ u < b ∧ b < v ∧ v < c ∧ deriv f u = 0 ∧ deriv f v = 0

theorem prove_claim_1 : claim_1 := by
  intro f a b c hab hbc hc _ hd he
  obtain ⟨u,hu,du⟩ := exists_deriv_eq_zero hab (hc.mono (Set.Icc_subset_Icc_right hbc.le)) hd
  obtain ⟨v,hv,dv⟩ := exists_deriv_eq_zero hbc (hc.mono (Set.Icc_subset_Icc_left hab.le)) he
  exact ⟨u,v,hu.1,hu.2,hv.1,hv.2,du,dv⟩

noncomputable def optics (r s G t : ℝ) :=
  (1 - Real.sqrt (r*s)*G)^2 + 4*Real.sqrt (r*s)*G*sin t^2

def denom (r s G : ℝ) := (1-r)*(G-1)*(1+s*G)

def claim_2 : Prop :=
  ∀ r s z t x y w : ℝ, 0 ≤ r → 0 ≤ s → z ≠ 0 → 1-s ≠ 0 →
    optics r s (exp z) t ≠ 0 → denom r s (exp z) ≠ 0 →
    w = y * ((1-r)*(1-s)*exp z / optics r s (exp z) t) →
    x = w * ((1-exp (-z))*(1+s*exp z)/((1-s)*z)) →
    y = optics r s (exp z) t / denom r s (exp z) * z * x

theorem prove_claim_2 : claim_2 := by
  intro r s z t x y w _ _ hz hs hn hd hw hx
  rw [hx, hw, Real.exp_neg]
  have hg := Real.exp_ne_zero z
  field_simp
  unfold denom
  ring

noncomputable def normalized (r s G t x : ℝ) :=
  log G * optics r s G t / denom r s G * x

def claim_3 : Prop :=
  ∀ r s z t x y : ℝ, 0 ≤ r → 0 ≤ s → denom r s (exp z) ≠ 0 →
    y = optics r s (exp z) t / denom r s (exp z) * z * x →
    y = normalized r s (exp z) t x

theorem prove_claim_3 : claim_3 := by
  intro r s z t x y _ _ _ h
  rw [h,normalized,Real.log_exp]
  ring

structure Cavity where
  r : ℝ
  s : ℝ
  conf : ℝ
  g₀ : ℝ
  len : ℝ
  loss : ℝ
  b : ℝ
  φ₀ : ℝ

noncomputable def gain (p : Cavity) (x : ℝ) :=
  exp ((p.conf*p.g₀/(x+1)-p.loss)*p.len)
noncomputable def phi (p : Cavity) (x : ℝ) :=
  p.φ₀ + p.g₀*p.len*p.b/2*(x/(1+x))
noncomputable def firstT (p : Cavity) (G : ℝ) :=
  log G * (1-Real.sqrt (p.r*p.s)*G)^2 / denom p.r p.s G
noncomputable def secondT (p : Cavity) (G : ℝ) :=
  4*log G*Real.sqrt (p.r*p.s)*G / denom p.r p.s G
noncomputable def t₁ (p : Cavity) := firstT p ∘ gain p
noncomputable def t₂ (p : Cavity) := secondT p ∘ gain p
noncomputable def curve (p : Cavity) (x : ℝ) :=
  t₁ p x * x + t₂ p x * (sin (phi p x)^2*x)
def regular (p : Cavity) (x : ℝ) : Prop :=
  0 ≤ p.r ∧ 0 ≤ p.s ∧ 0 ≤ x ∧ denom p.r p.s (gain p x) ≠ 0

def claim_4 : Prop :=
  ∀ (p : Cavity) (x : ℝ), regular p x →
    DifferentiableAt ℝ (t₁ p) x → DifferentiableAt ℝ (t₂ p) x →
    DifferentiableAt ℝ (phi p) x →
    deriv (curve p) x = deriv (t₁ p) x*x + t₁ p x +
      deriv (t₂ p) x*sin (phi p x)^2*x +
      t₂ p x*(sin (phi p x)^2+sin (2*phi p x)*x*deriv (phi p) x)

theorem prove_claim_4 : claim_4 := by
  intro p x _ h₁ h₂ hφ
  have h := (h₁.hasDerivAt.mul (hasDerivAt_id' x)).add
    (h₂.hasDerivAt.mul (((hφ.hasDerivAt.sin).pow 2).mul (hasDerivAt_id' x)))
  unfold curve
  refine h.deriv.trans ?_
  simp only [Pi.mul_apply, Pi.pow_apply, Real.sin_two_mul]
  ring

noncomputable def d2 (f : ℝ → ℝ) := deriv (deriv f)
noncomputable def d3 (f : ℝ → ℝ) := deriv (d2 f)

def claim_5 : Prop :=
  ∀ (p : Cavity) (x : ℝ), regular p x →
    let a := t₁ p
    let b := t₂ p
    let f := phi p
    d2 (curve p) x = d2 a x*x + 2*deriv a x + d2 b x*sin (f x)^2*x +
      deriv b x*(2*sin (f x)^2 + sin (2*f x)*x) +
      b x*(d2 f x*sin (2*f x)*x + 2*(deriv f x)^2*cos (2*f x)*x + 2*deriv f x*sin (2*f x))

def claim_6 : Prop :=
  ∀ (p : Cavity) (x : ℝ), regular p x →
    let a := t₁ p
    let b := t₂ p
    let f := phi p
    d3 (curve p) x = d3 a x*x + 3*d2 a x + d3 b x*sin (f x)^2*x +
      d2 b x*(3*sin (f x)^2 + deriv f x*sin (2*f x)*x + sin (2*f x)*x) +
      deriv b x*(d2 f x*sin (2*f x)*x + 2*(deriv f x)^2*cos (2*f x)*x +
        2*deriv f x*(2*sin (2*f x)+cos (2*f x)*x)+sin (2*f x)) *
      b x*(d3 f x*sin (2*f x)*x + 3*d2 f x*sin (2*f x) +
        6*d2 f x*deriv f x*cos (2*f x)*x - 4*(deriv f x)^3*sin (2*f x)*x +
        6*(deriv f x)^2*cos (2*f x))

def claim_7 : Prop :=
  ∀ (p : Cavity) (x : ℝ), regular p x →
    DifferentiableAt ℝ (gain p) x →
    DifferentiableAt ℝ (firstT p) (gain p x) →
    DifferentiableAt ℝ (secondT p) (gain p x) →
    deriv (t₁ p) x = deriv (firstT p) (gain p x)*deriv (gain p) x ∧
    deriv (t₂ p) x = deriv (secondT p) (gain p x)*deriv (gain p) x

theorem prove_claim_7 : claim_7 := by
  intro p x _ hg h₁ h₂
  exact ⟨(h₁.hasDerivAt.comp x hg.hasDerivAt).deriv,
    (h₂.hasDerivAt.comp x hg.hasDerivAt).deriv⟩

def claim_8 : Prop :=
  ∀ (p : Cavity) (x : ℝ), x+1 ≠ 0 → deriv (gain p) x =
    -(p.conf*p.g₀*p.len)/(exp ((p.loss-p.conf*p.g₀/(x+1))*p.len)*(x+1)^2)

theorem prove_claim_8 : claim_8 := by
  intro p x hx
  have h := (((hasDerivAt_const x (p.conf*p.g₀)).div
    ((hasDerivAt_id' x).add_const 1) hx).sub_const p.loss).mul_const p.len
  have hn : (p.loss-p.conf*p.g₀/(x+1))*p.len = -((p.conf*p.g₀/(x+1)-p.loss)*p.len) := by ring
  unfold gain
  refine h.exp.deriv.trans ?_
  simp only [Pi.div_apply]
  rw [hn,Real.exp_neg]
  field_simp
  ring

def claim_9 : Prop :=
  ∀ (p : Cavity) (x : ℝ), x+1 ≠ 0 → deriv (phi p) x = p.g₀*p.len*p.b/(2*(x+1)^2)

theorem prove_claim_9 : claim_9 := by
  intro p x hx
  have he : 1+x ≠ 0 := by rwa [add_comm]
  have h := (((hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add 1) he).const_mul
    (p.g₀*p.len*p.b/2)).const_add p.φ₀
  unfold phi
  refine h.deriv.trans ?_
  rw [add_comm (1:ℝ) x]
  field_simp
  ring

def claim_10 : Prop :=
  ∀ (p : Cavity) (x₀ : ℝ), 0 < p.conf → p.conf ≤ 1 → 0 < p.g₀ → 0 < p.len →
    0 < p.b → p.φ₀ < 0 → 0 ≤ x₀ → phi p x₀ < 0 → phi p (2*x₀) = 0 →
    p.conf*p.g₀*p.len*p.b+2*p.φ₀ ≠ 0 →
    x₀ = -p.φ₀/(p.conf*p.g₀*p.len*p.b+2*p.φ₀)

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  have e := h ⟨3/10,3/10,1/10,50000,1/2000,1000,24/5,-1⟩ (1/118)
  norm_num [phi] at e

noncomputable def cubic (d a b c h x : ℝ) :=
  d + a*(x-h) + 1/2*b*(x-h)^2 + 1/6*c*(x-h)^3
noncomputable def poly (a b c h x : ℝ) :=
  c/2*x^2 + (b-c*h)*x + (c/2*h^2-b*h+a)
noncomputable def centered (a b c u : ℝ) := c*u^2/2 + b*u + a
def discPrint (a b c : ℝ) := b^2-a*c

def claim_11 : Prop :=
  ∀ d a b c h x : ℝ, HasDerivAt (cubic d a b c h) (poly a b c h x) x

theorem prove_claim_11 : claim_11 := by
  intro d a b c h x
  have t := (hasDerivAt_id' x).sub_const h
  have ht := ((((t.const_mul a).const_add d).add ((t.pow 2).const_mul (1/2*b))).add
    ((t.pow 3).const_mul (1/6*c)))
  convert ht using 1
  · rfl
  · unfold poly
    ring

def claim_12 : Prop :=
  ∀ d a b c h x : ℝ, (deriv (cubic d a b c h) x = 0 ↔ poly a b c h x = 0) ∧
    (poly a b c h x = 0 ↔ centered a b c (x-h) = 0)

theorem prove_claim_12 : claim_12 := by
  intro d a b c h x
  have e : poly a b c h x = centered a b c (x-h) := by unfold poly centered; ring
  rw [(prove_claim_11 d a b c h x).deriv, e]
  exact ⟨Iff.rfl, Iff.rfl⟩

def claim_13 : Prop :=
  ∀ a b c h : ℝ, c ≠ 0 →
    (b-c*h)^2-4*(c/2)*(c/2*h^2-b*h+a) = discPrint a b c

theorem refute_claim_13 : ¬ claim_13 := by
  intro h
  have e := h 3 2 1 4 (by norm_num)
  norm_num [discPrint] at e

def claim_14 : Prop :=
  ∀ a b c h : ℝ, c ≠ 0 → 0 < discPrint a b c →
    ∃ x y : ℝ, x ≠ y ∧ poly a b c h x = 0 ∧ poly a b c h y = 0

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  obtain ⟨x,_,_,hx,_⟩ := h 3 2 1 4 (by norm_num) (by norm_num [discPrint])
  unfold poly at hx
  nlinarith only [hx,sq_nonneg (x-2)]

def claim_15 : Prop :=
  ∀ a b c u v : ℝ, c ≠ 0 → u ≠ v → centered a b c u = 0 → centered a b c v = 0 →
    0 < discPrint a b c ∧ 2*discPrint a b c = b^2+c^2*(u-v)^2/4

theorem prove_claim_15 : claim_15 := by
  intro a b c u v hc huv hu hv
  unfold centered at hu hv
  have h : c*(u+v)+2*b = 0 := by
    apply (mul_eq_zero.mp (show (u-v)*(c*(u+v)+2*b) = 0 by
      linear_combination 2*hu - 2*hv)).resolve_left (sub_ne_zero.mpr huv)
  have hb : b = -(c*(u+v))/2 := by linarith only [h]
  have ha : a = c*u*v/2 := by
    rw [hb] at hu
    linear_combination hu
  have hid : 2*discPrint a b c = b^2+c^2*(u-v)^2/4 := by
    unfold discPrint
    rw [ha,hb]
    ring
  have hp := sq_pos_of_ne_zero (mul_ne_zero hc (sub_ne_zero.mpr huv))
  rw [mul_pow] at hp
  exact ⟨by linarith only [hp,hid,sq_nonneg b],hid⟩

noncomputable def xOne (a b c h : ℝ) := (c*h-b+Real.sqrt (discPrint a b c))/c
noncomputable def xTwo (a b c h : ℝ) := (c*h-b-Real.sqrt (discPrint a b c))/c

def claim_16 : Prop :=
  ∀ a b c h : ℝ, c ≠ 0 → 0 < discPrint a b c → poly a b c h (xOne a b c h) = 0

theorem refute_claim_16 : ¬ claim_16 := by
  intro h
  have e := h 3 2 1 4 (by norm_num) (by norm_num [discPrint])
  norm_num [poly,xOne,discPrint] at e

def claim_17 : Prop :=
  ∀ a b c h : ℝ, c ≠ 0 → 0 < discPrint a b c → poly a b c h (xTwo a b c h) = 0

theorem refute_claim_17 : ¬ claim_17 := by
  intro h
  have e := h 3 2 1 4 (by norm_num) (by norm_num [discPrint])
  norm_num [poly,xTwo,discPrint] at e

noncomputable def printedPower (p : Cavity) (x Is A : ℝ) :=
  log (gain p x)*optics p.r p.s (gain p x) (phi p x)/denom p.r p.s (gain p x)*x*Is*A

def claim_18 : Prop :=
  ∀ (p : Cavity) (a b c h Is A : ℝ), c ≠ 0 → 0 < discPrint a b c → 0 < Is → 0 < A →
    let x₂ := xTwo a b c h
    regular p x₂ → curve p x₂*Is*A = printedPower p x₂ Is A

theorem power_at (p : Cavity) (x Is A : ℝ) :
    curve p x*Is*A = printedPower p x Is A := by
  simp only [curve, t₁, t₂, Function.comp_apply, firstT, secondT, printedPower, optics]
  ring

theorem prove_claim_18 : claim_18 := by
  intro p a b c h Is A _ _ _ _
  exact fun _ => power_at p (xTwo a b c h) Is A

def claim_19 : Prop :=
  ∀ (p : Cavity) (a b c h Is A : ℝ), c ≠ 0 → 0 < discPrint a b c → 0 < Is → 0 < A →
    let x₁ := xOne a b c h
    regular p x₁ → curve p x₁*Is*A = printedPower p x₁ Is A

theorem prove_claim_19 : claim_19 := by
  intro p a b c h Is A _ _ _ _
  exact fun _ => power_at p (xOne a b c h) Is A

def claim_20 : Prop :=
  ∀ (p : Cavity) (a b c h Is A : ℝ), c ≠ 0 → 0 < discPrint a b c → 0 < Is → 0 < A →
    let x₁ := xOne a b c h
    let x₂ := xTwo a b c h
    regular p x₁ → regular p x₂ →
    (curve p x₂-curve p x₁)*Is*A =
      printedPower p x₂ Is A - printedPower p x₁ Is A

theorem prove_claim_20 : claim_20 := by
  intro p a b c h Is A _ _ _ _
  dsimp only
  intro _ _
  rw [← power_at, ← power_at]
  ring

end Audit.A4236
