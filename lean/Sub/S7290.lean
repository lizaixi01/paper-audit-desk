import Mathlib
import Audit.A4236

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7290

open Real Filter Topology
open Audit.A4236



noncomputable def Ftest (a b f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * a x + x * b x * (Real.sin (f x)) ^ 2

theorem second_deriv_Ftest
    (a b f : ℝ → ℝ) (x : ℝ)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (hf : DifferentiableAt ℝ f x)
    (hda : DifferentiableAt ℝ (deriv a) x) (hdb : DifferentiableAt ℝ (deriv b) x)
    (hdf : DifferentiableAt ℝ (deriv f) x)
    (haN : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ a y)
    (hbN : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ b y)
    (hfN : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) :
    deriv (deriv (Ftest a b f)) x =
      deriv (deriv a) x * x + 2 * deriv a x +
      deriv (deriv b) x * Real.sin (f x) ^ 2 * x +
      deriv b x * (2 * Real.sin (f x) ^ 2 + 2 * Real.sin (2 * f x) * x * deriv f x) +
      b x * (deriv (deriv f) x * Real.sin (2 * f x) * x +
        2 * (deriv f x) ^ 2 * Real.cos (2 * f x) * x +
        2 * deriv f x * Real.sin (2 * f x)) := by
  let F1 : ℝ → ℝ := fun y =>
    y * deriv a y + a y + y * deriv b y * (Real.sin (f y)) ^ 2 +
      b y * (Real.sin (f y)) ^ 2 + y * b y * Real.sin (2 * f y) * deriv f y
  have hsin2_ev : ∀ᶠ y in 𝓝 x,
      HasDerivAt (fun y => (Real.sin (f y)) ^ 2) (Real.sin (2 * f y) * deriv f y) y := by
    filter_upwards [hfN] with y hfy
    have h := (hfy.hasDerivAt.sin).pow 2
    convert h using 1
    rw [Real.sin_two_mul]
    ring
  have hEv : deriv (Ftest a b f) =ᶠ[𝓝 x] F1 := by
    filter_upwards [haN, hbN, hsin2_ev] with y hay hby hsin2
    have h1 : HasDerivAt (fun y => y * a y) (a y + y * deriv a y) y := by
      have h := (hasDerivAt_id' y).mul hay.hasDerivAt
      convert h using 1
      ring
    have h2 : HasDerivAt (fun y => y * b y * (Real.sin (f y)) ^ 2)
        ((b y + y * deriv b y) * (Real.sin (f y)) ^ 2 +
          y * b y * (Real.sin (2 * f y) * deriv f y)) y := by
      have h := ((hasDerivAt_id' y).mul hby.hasDerivAt).mul hsin2
      convert h using 1
      simp only [Pi.mul_apply]
      ring
    have hsum : HasDerivAt (fun y => y * a y + y * b y * (Real.sin (f y)) ^ 2) (F1 y) y := by
      have h := h1.add h2
      convert h using 1
      unfold F1
      ring
    exact hsum.deriv
  -- Now differentiate F1 at x.
  have hsin2x : HasDerivAt (fun y => (Real.sin (f y)) ^ 2) (Real.sin (2 * f x) * deriv f x) x := by
    have h := (hf.hasDerivAt.sin).pow 2
    convert h using 1
    rw [Real.sin_two_mul]
    ring
  have hsin2fx : HasDerivAt (fun y => Real.sin (2 * f y)) (Real.cos (2 * f x) * (2 * deriv f x)) x := by
    have h2 : HasDerivAt (fun y => 2 * f y) (2 * deriv f x) x := hf.hasDerivAt.const_mul 2
    exact h2.sin
  have hA : HasDerivAt (fun y => y * deriv a y) (deriv a x + x * deriv (deriv a) x) x := by
    have h := (hasDerivAt_id' x).mul hda.hasDerivAt
    convert h using 1
    ring
  have hB : HasDerivAt a (deriv a x) x := ha.hasDerivAt
  have hC1 : HasDerivAt (fun y => y * deriv b y) (deriv b x + x * deriv (deriv b) x) x := by
    have h := (hasDerivAt_id' x).mul hdb.hasDerivAt
    convert h using 1
    ring
  have hC : HasDerivAt (fun y => y * deriv b y * (Real.sin (f y)) ^ 2)
      ((deriv b x + x * deriv (deriv b) x) * (Real.sin (f x)) ^ 2 +
        (x * deriv b x) * (Real.sin (2 * f x) * deriv f x)) x := by
    have h := hC1.mul hsin2x
    convert h using 1
  have hD : HasDerivAt (fun y => b y * (Real.sin (f y)) ^ 2)
      (deriv b x * (Real.sin (f x)) ^ 2 +
        b x * (Real.sin (2 * f x) * deriv f x)) x := by
    have h := hb.hasDerivAt.mul hsin2x
    convert h using 1
  have hE1 : HasDerivAt (fun y => y * b y) (b x + x * deriv b x) x := by
    have h := (hasDerivAt_id' x).mul hb.hasDerivAt
    convert h using 1
    ring
  have hE : HasDerivAt (fun y => y * b y * Real.sin (2 * f y) * deriv f y)
      ((b x + x * deriv b x) * Real.sin (2 * f x) * deriv f x +
        (x * b x) * (Real.cos (2 * f x) * (2 * deriv f x)) * deriv f x +
        (x * b x) * Real.sin (2 * f x) * deriv (deriv f) x) x := by
    have h := (hE1.mul hsin2fx).mul hdf.hasDerivAt
    convert h using 1
    simp only [Pi.mul_apply]
    ring
  have hF1 : HasDerivAt F1
      (deriv (deriv a) x * x + 2 * deriv a x +
      deriv (deriv b) x * Real.sin (f x) ^ 2 * x +
      deriv b x * (2 * Real.sin (f x) ^ 2 + 2 * Real.sin (2 * f x) * x * deriv f x) +
      b x * (deriv (deriv f) x * Real.sin (2 * f x) * x +
        2 * (deriv f x) ^ 2 * Real.cos (2 * f x) * x +
        2 * deriv f x * Real.sin (2 * f x))) x := by
    have h := (((hA.add hB).add hC).add hD).add hE
    convert h using 1
    ring
  have hsec : HasDerivAt (deriv (Ftest a b f))
      (deriv (deriv a) x * x + 2 * deriv a x +
      deriv (deriv b) x * Real.sin (f x) ^ 2 * x +
      deriv b x * (2 * Real.sin (f x) ^ 2 + 2 * Real.sin (2 * f x) * x * deriv f x) +
      b x * (deriv (deriv f) x * Real.sin (2 * f x) * x +
        2 * (deriv f x) ^ 2 * Real.cos (2 * f x) * x +
        2 * deriv f x * Real.sin (2 * f x))) x :=
    hF1.congr_of_eventuallyEq hEv
  exact hsec.deriv



noncomputable def P : Cavity :=
  { r := 1/4, s := 1/4, conf := 1, g₀ := 2, len := 1, loss := 0, b := 1, φ₀ := Real.pi/4 - 1/2 }

lemma sqrt_rs : Real.sqrt (P.r * P.s) = 1/4 := by
  rw [show P.r * P.s = (1/4 : ℝ)^2 by norm_num [P]]
  exact Real.sqrt_sq (by norm_num)

lemma gainP_eq : gain P = fun x : ℝ => Real.exp (2 / (x + 1)) := by
  funext x; simp [gain, P]

lemma phiP_eq : phi P = fun x : ℝ => (Real.pi/4 - 1/2) + x / (1 + x) := by
  funext x; simp [phi, P]

lemma gainP_one : gain P 1 = Real.exp 1 := by
  rw [gainP_eq]; norm_num

lemma phiP_one : phi P 1 = Real.pi / 4 := by
  rw [phiP_eq]; ring

lemma denomP_ne_zero : denom P.r P.s (gain P 1) ≠ 0 := by
  rw [gainP_one]
  have h : denom P.r P.s (Real.exp 1) = (3/4) * (Real.exp 1 - 1) * (1 + Real.exp 1 / 4) := by
    simp only [denom, P]; ring
  rw [h]
  have he : Real.exp 1 ≠ 1 := by have := Real.exp_one_gt_two; linarith
  have he2 : 1 + Real.exp 1 / 4 ≠ 0 := by have := Real.exp_pos 1; linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr he)) he2

lemma regularP_one : regular P 1 := by
  refine ⟨by norm_num [P], by norm_num [P], by norm_num, denomP_ne_zero⟩

lemma contDiffAt_phiP : ContDiffAt ℝ 2 (phi P) 1 := by
  rw [phiP_eq]
  have h2 : ContDiffAt ℝ 2 (fun x : ℝ => 1 + x) 1 := contDiffAt_const.add contDiffAt_id
  have hdiv : ContDiffAt ℝ 2 (fun x : ℝ => x / (1 + x)) 1 := contDiffAt_id.div h2 (by norm_num)
  exact contDiffAt_const.add hdiv

lemma contDiffAt_gainP : ContDiffAt ℝ 2 (gain P) 1 := by
  rw [gainP_eq]
  have h2 : ContDiffAt ℝ 2 (fun x : ℝ => x + 1) 1 := contDiffAt_id.add contDiffAt_const
  have hdiv : ContDiffAt ℝ 2 (fun x : ℝ => 2 / (x + 1)) 1 := contDiffAt_const.div h2 (by norm_num)
  exact hdiv.exp

lemma firstTP_eq (G : ℝ) :
    firstT P G = Real.log G * (1 - (1/4)*G)^2 / ((3/4)*(G-1)*(1+(1/4)*G)) := by
  unfold firstT
  rw [sqrt_rs]
  simp only [P, denom]
  ring_nf

lemma secondTP_eq (G : ℝ) (h1 : G ≠ 1) (h4 : G ≠ -4) :
    secondT P G = (16/3) * (G * Real.log G) / ((G - 1) * (G + 4)) := by
  unfold secondT
  rw [sqrt_rs]
  simp only [P, denom]
  have h4' : 1 + (1/4) * G ≠ 0 := by intro h; apply h4; linarith
  field_simp [h1, h4']
  ring

lemma contDiffAt_firstTP : ContDiffAt ℝ 2 (firstT P) (Real.exp 1) := by
  have heq : firstT P = fun G : ℝ => Real.log G * (1 - (1/4)*G)^2 / ((3/4)*(G-1)*(1+(1/4)*G)) := by
    funext G; exact firstTP_eq G
  rw [heq]
  have hlog : ContDiffAt ℝ 2 Real.log (Real.exp 1) := contDiffAt_log.mpr (Real.exp_ne_zero 1)
  have hG : ContDiffAt ℝ 2 (fun G : ℝ => G) (Real.exp 1) := contDiffAt_id
  have hsq : ContDiffAt ℝ 2 (fun G : ℝ => (1 - (1/4)*G)^2) (Real.exp 1) := by
    have hlin : ContDiffAt ℝ 2 (fun G : ℝ => 1 - (1/4)*G) (Real.exp 1) :=
      contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
    exact hlin.pow 2
  have hnum : ContDiffAt ℝ 2 (fun G : ℝ => Real.log G * (1 - (1/4)*G)^2) (Real.exp 1) :=
    hlog.mul hsq
  have hden1 : ContDiffAt ℝ 2 (fun G : ℝ => G - 1) (Real.exp 1) := hG.sub contDiffAt_const
  have hden2 : ContDiffAt ℝ 2 (fun G : ℝ => 1 + (1/4)*G) (Real.exp 1) :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have h34 : ContDiffAt ℝ 2 (fun _ : ℝ => (3/4 : ℝ)) (Real.exp 1) := contDiffAt_const
  have hden : ContDiffAt ℝ 2 (fun G : ℝ => (3/4)*(G-1)*(1+(1/4)*G)) (Real.exp 1) :=
    (h34.mul hden1).mul hden2
  have hdenne : (3/4)*(Real.exp 1-1)*(1+(1/4)*Real.exp 1) ≠ 0 := by
    have h1 : Real.exp 1 ≠ 1 := by have := Real.exp_one_gt_two; linarith
    have h2 : 1 + (1/4)*Real.exp 1 ≠ 0 := by have := Real.exp_pos 1; linarith
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h1)) h2
  exact hnum.div hden hdenne

lemma contDiffAt_secondTP : ContDiffAt ℝ 2 (secondT P) (Real.exp 1) := by
  have hev : secondT P =ᶠ[𝓝 (Real.exp 1)]
      fun G : ℝ => (16/3) * (G * Real.log G) / ((G - 1) * (G + 4)) := by
    have h1 : Real.exp 1 ≠ 1 := by have := Real.exp_one_gt_two; linarith
    have h4 : Real.exp 1 ≠ -4 := by have := Real.exp_pos 1; linarith
    filter_upwards [eventually_ne_nhds h1, eventually_ne_nhds h4] with G hG1 hG4
    exact secondTP_eq G hG1 hG4
  have hlog : ContDiffAt ℝ 2 Real.log (Real.exp 1) := contDiffAt_log.mpr (Real.exp_ne_zero 1)
  have hG : ContDiffAt ℝ 2 (fun G : ℝ => G) (Real.exp 1) := contDiffAt_id
  have h163 : ContDiffAt ℝ 2 (fun _ : ℝ => (16/3 : ℝ)) (Real.exp 1) := contDiffAt_const
  have hnum : ContDiffAt ℝ 2 (fun G : ℝ => (16/3) * (G * Real.log G)) (Real.exp 1) :=
    h163.mul (hG.mul hlog)
  have hden1 : ContDiffAt ℝ 2 (fun G : ℝ => G - 1) (Real.exp 1) := hG.sub contDiffAt_const
  have hden2 : ContDiffAt ℝ 2 (fun G : ℝ => G + 4) (Real.exp 1) := hG.add contDiffAt_const
  have hden : ContDiffAt ℝ 2 (fun G : ℝ => (G - 1) * (G + 4)) (Real.exp 1) := hden1.mul hden2
  have hdenne : (Real.exp 1 - 1) * (Real.exp 1 + 4) ≠ 0 := by
    have h := Real.exp_one_gt_two; have hp := Real.exp_pos 1
    apply mul_ne_zero <;> linarith
  have hrat : ContDiffAt ℝ 2 (fun G : ℝ => (16/3) * (G * Real.log G) / ((G - 1) * (G + 4))) (Real.exp 1) :=
    hnum.div hden hdenne
  exact hrat.congr_of_eventuallyEq hev

lemma contDiffAt_t1P : ContDiffAt ℝ 2 (t₁ P) 1 := by
  have h1 : ContDiffAt ℝ 2 (firstT P) (gain P 1) := by rw [gainP_one]; exact contDiffAt_firstTP
  have h : ContDiffAt ℝ 2 (firstT P ∘ gain P) 1 :=
    ContDiffAt.comp (f := gain P) (g := firstT P) 1 h1 contDiffAt_gainP
  simpa [t₁] using h

lemma contDiffAt_t2P : ContDiffAt ℝ 2 (t₂ P) 1 := by
  have h1 : ContDiffAt ℝ 2 (secondT P) (gain P 1) := by rw [gainP_one]; exact contDiffAt_secondTP
  have h : ContDiffAt ℝ 2 (secondT P ∘ gain P) 1 :=
    ContDiffAt.comp (f := gain P) (g := secondT P) 1 h1 contDiffAt_gainP
  simpa [t₂] using h

lemma gainP_deriv : deriv (gain P) 1 = -Real.exp 1 / 2 := by
  rw [gainP_eq]
  have hlin : HasDerivAt (fun x : ℝ => x + 1) 1 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).add_const 1
  have hdiv : HasDerivAt (fun x : ℝ => 2 / (x + 1)) (-(2:ℝ) / (1 + 1)^2) 1 := by
    have h := (hasDerivAt_const (1:ℝ) (2:ℝ)).div hlin (by norm_num)
    convert h using 1
    ring
  have hexp := hdiv.exp
  rw [hexp.deriv]
  norm_num
  ring

lemma phiP_deriv : deriv (phi P) 1 = 1/4 := by
  have h := Audit.A4236.prove_claim_9 P 1 (by norm_num)
  rw [h]
  norm_num [P]

lemma secondTP_eventuallyEq :
    secondT P =ᶠ[𝓝 (Real.exp 1)]
      fun G : ℝ => (16/3) * (G * Real.log G) / ((G - 1) * (G + 4)) := by
  have h1 : Real.exp 1 ≠ 1 := by have := Real.exp_one_gt_two; linarith
  have h4 : Real.exp 1 ≠ -4 := by have := Real.exp_pos 1; linarith
  filter_upwards [eventually_ne_nhds h1, eventually_ne_nhds h4] with G hG1 hG4
  exact secondTP_eq G hG1 hG4

lemma secondTP_deriv :
    deriv (secondT P) (Real.exp 1) =
      (16/3) * (3 * Real.exp 1 - 8) / ((Real.exp 1 - 1) * (Real.exp 1 + 4))^2 := by
  rw [secondTP_eventuallyEq.deriv_eq]
  have he0 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hlog : HasDerivAt Real.log (Real.exp 1)⁻¹ (Real.exp 1) := Real.hasDerivAt_log he0
  have hG : HasDerivAt (fun G : ℝ => G) 1 (Real.exp 1) := hasDerivAt_id' (Real.exp 1)
  have hgl : HasDerivAt (fun G : ℝ => G * Real.log G)
      (1 * Real.log (Real.exp 1) + Real.exp 1 * (Real.exp 1)⁻¹) (Real.exp 1) := hG.mul hlog
  have hn : HasDerivAt (fun G : ℝ => (16/3) * (G * Real.log G))
      ((16/3) * (1 * Real.log (Real.exp 1) + Real.exp 1 * (Real.exp 1)⁻¹)) (Real.exp 1) :=
    hgl.const_mul (16/3)
  have hd1 : HasDerivAt (fun G : ℝ => G - 1) 1 (Real.exp 1) := hG.sub_const 1
  have hd2 : HasDerivAt (fun G : ℝ => G + 4) 1 (Real.exp 1) := hG.add_const 4
  have hden : HasDerivAt (fun G : ℝ => (G - 1) * (G + 4))
      (1 * (Real.exp 1 + 4) + (Real.exp 1 - 1) * 1) (Real.exp 1) := hd1.mul hd2
  have hdenne : (Real.exp 1 - 1) * (Real.exp 1 + 4) ≠ 0 := by
    have h := Real.exp_one_gt_two; have hp := Real.exp_pos 1
    apply mul_ne_zero <;> linarith
  have hq := hn.div hden hdenne
  have hqder : deriv (fun G : ℝ => (16/3) * (G * Real.log G) / ((G - 1) * (G + 4))) (Real.exp 1) =
      ((16/3) * (1 * Real.log (Real.exp 1) + Real.exp 1 * (Real.exp 1)⁻¹) * ((Real.exp 1 - 1) * (Real.exp 1 + 4)) -
        16/3 * (Real.exp 1 * Real.log (Real.exp 1)) * (1 * (Real.exp 1 + 4) + (Real.exp 1 - 1) * 1)) /
      ((Real.exp 1 - 1) * (Real.exp 1 + 4)) ^ 2 := by
    convert hq.deriv using 1
  rw [hqder, Real.log_exp]
  have hmul : Real.exp 1 * (Real.exp 1)⁻¹ = 1 := mul_inv_cancel₀ he0
  rw [hmul]
  field_simp [hdenne]
  ring

lemma t2P_deriv : deriv (t₂ P) 1 =
    deriv (secondT P) (gain P 1) * deriv (gain P) 1 := by
  have hd2 : DifferentiableAt ℝ (secondT P) (gain P 1) := by
    have h : ContDiffAt ℝ 2 (secondT P) (gain P 1) := by rw [gainP_one]; exact contDiffAt_secondTP
    exact h.differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ (gain P) 1 := contDiffAt_gainP.differentiableAt (by norm_num)
  have hchain := deriv_comp (h := gain P) (h₂ := secondT P) (x := 1) hd2 hdg
  simpa [t₂] using hchain

lemma t2P_deriv_ne_zero : deriv (t₂ P) 1 ≠ 0 := by
  rw [t2P_deriv, gainP_one, secondTP_deriv, gainP_deriv]
  have he := Real.exp_pos 1
  have he2 := Real.exp_one_gt_two
  have hd9 := Real.exp_one_gt_d9
  apply mul_ne_zero
  · apply div_ne_zero
    · apply mul_ne_zero (by norm_num)
      linarith
    · apply pow_ne_zero
      apply mul_ne_zero <;> linarith
  · apply div_ne_zero
    · exact neg_ne_zero.mpr (ne_of_gt he)
    · norm_num

theorem solution : ¬ Audit.A4236.claim_5 := by
  intro h
  have ha : DifferentiableAt ℝ (t₁ P) 1 := contDiffAt_t1P.differentiableAt (by norm_num)
  have hb : DifferentiableAt ℝ (t₂ P) 1 := contDiffAt_t2P.differentiableAt (by norm_num)
  have hf : DifferentiableAt ℝ (phi P) 1 := contDiffAt_phiP.differentiableAt (by norm_num)
  have hda : DifferentiableAt ℝ (deriv (t₁ P)) 1 := by
    have hcd : ContDiffAt ℝ 1 (deriv (t₁ P)) 1 :=
      contDiffAt_t1P.derivWithin (m := 1) (by norm_num)
    exact hcd.differentiableAt (by norm_num)
  have hdb : DifferentiableAt ℝ (deriv (t₂ P)) 1 := by
    have hcd : ContDiffAt ℝ 1 (deriv (t₂ P)) 1 :=
      contDiffAt_t2P.derivWithin (m := 1) (by norm_num)
    exact hcd.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ (deriv (phi P)) 1 := by
    have hcd : ContDiffAt ℝ 1 (deriv (phi P)) 1 :=
      contDiffAt_phiP.derivWithin (m := 1) (by norm_num)
    exact hcd.differentiableAt (by norm_num)
  have haN : ∀ᶠ y in 𝓝 (1:ℝ), DifferentiableAt ℝ (t₁ P) y := by
    have h1 : ∀ᶠ y in 𝓝 (1:ℝ), ContDiffAt ℝ 2 (t₁ P) y := contDiffAt_t1P.eventually (by norm_num)
    filter_upwards [h1] with y hy
    exact hy.differentiableAt (by norm_num)
  have hbN : ∀ᶠ y in 𝓝 (1:ℝ), DifferentiableAt ℝ (t₂ P) y := by
    have h1 : ∀ᶠ y in 𝓝 (1:ℝ), ContDiffAt ℝ 2 (t₂ P) y := contDiffAt_t2P.eventually (by norm_num)
    filter_upwards [h1] with y hy
    exact hy.differentiableAt (by norm_num)
  have hfN : ∀ᶠ y in 𝓝 (1:ℝ), DifferentiableAt ℝ (phi P) y := by
    have h1 : ∀ᶠ y in 𝓝 (1:ℝ), ContDiffAt ℝ 2 (phi P) y := contDiffAt_phiP.eventually (by norm_num)
    filter_upwards [h1] with y hy
    exact hy.differentiableAt (by norm_num)
  have hcurve : curve P = Ftest (t₁ P) (t₂ P) (phi P) := by
    funext y
    simp [curve, Ftest]
    ring
  have hsec := second_deriv_Ftest (t₁ P) (t₂ P) (phi P) 1 ha hb hf hda hdb hdf haN hbN hfN
  rw [← hcurve] at hsec
  have hclaim := h P 1 regularP_one
  dsimp only at hclaim
  simp only [d2] at hclaim
  rw [hsec] at hclaim
  rw [phiP_one, phiP_deriv] at hclaim
  have hsin_sq : (Real.sin (Real.pi / 4)) ^ 2 = 1 / 2 := by
    rw [Real.sin_sq_eq_half_sub]
    have hc : Real.cos (2 * (Real.pi / 4)) = 0 := by
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    rw [hc]
    norm_num
  have hsin2 : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hcos2 : Real.cos (2 * (Real.pi / 4)) = 0 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  simp only [hsin_sq, hsin2, hcos2] at hclaim
  ring_nf at hclaim
  have hzero : deriv (t₂ P) 1 = 0 := by linarith
  exact t2P_deriv_ne_zero hzero

end Sub.S7290
