import Mathlib
import Audit.A4028
import Audit.A4028s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4028s13

open Set Filter
open scoped Topology

private theorem realGammaAtPositive {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.Gamma x := by
  let H : Set ℂ := {z | 0 < z.re}
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma H :=
    fun z hz => (Complex.hasDerivAt_Gamma_of_re_pos hz).differentiableAt.differentiableWithinAt
  have hr : (x : ℂ) ∈ H := by
    change 0 < (x : ℂ).re
    rw [Complex.ofReal_re]
    exact hx
  exact (hd.analyticOnNhd ho _ hr).re_ofReal

private theorem gammaFactorAtPositive {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    AnalyticAt ℝ (fun s : ℝ => Real.Gamma (1+a*s)) t := by
  have hab : 0 < 1+a*t := add_pos zero_lt_one (mul_pos ha ht)
  have hlin : AnalyticAt ℝ (fun s : ℝ => 1+a*s) t :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  exact (realGammaAtPositive hab).fun_comp (f := fun s : ℝ => 1 + a * s) hlin

private theorem analyticRpowConst {f : ℝ → ℝ} {t ρ : ℝ} (hf : AnalyticAt ℝ f t)
    (ht : 0 < f t) : AnalyticAt ℝ (fun s => f s ^ ρ) t := by
  have hlog := (hf.log ht).mul (analyticAt_const (v := ρ))
  have hx := hlog.rexp'
  have hev : ∀ᶠ s in 𝓝 t, f s ∈ Ioi (0 : ℝ) :=
    hf.continuousAt (isOpen_Ioi.mem_nhds (show f t ∈ Ioi (0 : ℝ) from ht))
  exact hx.congr (hev.mono fun s hs =>
    (Real.rpow_def_of_pos (show 0 < f s from hs) ρ).symm)

private noncomputable def gammaGridRatio {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) (s : ℝ) : ℝ :=
  ((∏ i, Real.Gamma (1+(∑ j, L i j)*s)) * (∏ j, Real.Gamma (1+(∑ i, L i j)*s))) /
    (∏ i, ∏ j, Real.Gamma (1+L i j*s)) ^ ρ

private theorem gammaGridAtPositive {m n : ℕ} [NeZero m] [NeZero n]
    (L : Fin m → Fin n → ℝ) (hL : ∀ i j, 0 < L i j) (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (gammaGridRatio L ρ) t ∧ 0 < gammaGridRatio L ρ t := by
  classical
  have ha : ∀ i : Fin m, 0 < ∑ j : Fin n, L i j :=
    fun i => Finset.sum_pos (fun j _ => hL i j) Finset.univ_nonempty
  have hb : ∀ j : Fin n, 0 < ∑ i : Fin m, L i j :=
    fun j => Finset.sum_pos (fun i _ => hL i j) Finset.univ_nonempty
  let A := fun s : ℝ => ∏ i, Real.Gamma (1+(∑ j, L i j)*s)
  let B := fun s : ℝ => ∏ j, Real.Gamma (1+(∑ i, L i j)*s)
  let D := fun s : ℝ => ∏ i, ∏ j, Real.Gamma (1+L i j*s)
  have ap : AnalyticAt ℝ A t :=
    Finset.analyticAt_fun_prod _ (fun i _ => gammaFactorAtPositive (ha i) ht)
  have bp : AnalyticAt ℝ B t :=
    Finset.analyticAt_fun_prod _ (fun j _ => gammaFactorAtPositive (hb j) ht)
  have dp : AnalyticAt ℝ D t :=
    Finset.analyticAt_fun_prod _ (fun i _ =>
      Finset.analyticAt_fun_prod _ (fun j _ => gammaFactorAtPositive (hL i j) ht))
  have gp : ∀ a : ℝ, 0 < a → 0 < Real.Gamma (1+a*t) :=
    fun a h => Real.Gamma_pos_of_pos (add_pos zero_lt_one (mul_pos h ht))
  have hd : 0 < D t := Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => gp _ (hL i j)))
  have hn : 0 < A t * B t :=
    mul_pos (Finset.prod_pos (fun i _ => gp _ (ha i))) (Finset.prod_pos (fun j _ => gp _ (hb j)))
  have hdp := Real.rpow_pos_of_pos hd ρ
  exact ⟨(ap.mul bp).div (analyticRpowConst dp hd) hdp.ne', div_pos hn hdp⟩

private theorem iteratedAnalytic {g : ℝ → ℝ} {t : ℝ} (h : AnalyticAt ℝ g t) (k : ℕ) :
    AnalyticAt ℝ (iteratedDeriv k g) t := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero]
    exact h
  | succ k ih =>
    change AnalyticAt ℝ (iteratedDeriv (k + 1) g) t
    rw [iteratedDeriv_succ]
    exact ih.deriv

private theorem entropyAsNaturalPower {m n : ℕ} (L : Fin m → Fin n → ℝ) :
    Audit.A4028.entropyR L 2 =
      Real.log
        (((∏ i, (Audit.A4028.rowMass L i) ^ (Audit.A4028.rowMass L i)) *
          (∏ j, (Audit.A4028.colMass L j) ^ (Audit.A4028.colMass L j))) /
         (∏ i, ∏ j, (L i j) ^ (L i j)) ^ (2 : ℕ)) := by
  unfold Audit.A4028.entropyR Audit.A4028.productR
  rw [← Real.rpow_natCast, Nat.cast_ofNat]

private theorem logRatioAnalytic {m n : ℕ} [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ)
    (hL : ∀ i j, 0 < L i j) :
    AnalyticOnNhd ℝ (Audit.A4028.lnR L 2) (Ioi (0 : ℝ)) := by
  intro t ht
  obtain ⟨h1,h2⟩ := gammaGridAtPositive L hL 2 ht
  exact h1.log h2

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4028.claim_13 ↔ Audit.A4028s13.claim_1 := by
  constructor
  · intro h m n hm hn L hL
    letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    obtain ⟨_, hb, hrange⟩ := h m n L hL
    have hlog := logRatioAnalytic L hL
    have h1 : AnalyticOnNhd ℝ (deriv (Audit.A4028.lnR L 2)) (Ioi (0 : ℝ)) :=
      fun t ht => (hlog t ht).deriv
    have h2 : AnalyticOnNhd ℝ (deriv (deriv (Audit.A4028.lnR L 2))) (Ioi (0 : ℝ)) :=
      fun t ht => (h1 t ht).deriv
    rw [entropyAsNaturalPower] at hrange
    exact ⟨⟨fun t ht => (hb.1 t ht).1, h1.contDiffOn_of_completeSpace,
      h2.contDiffOn_of_completeSpace, fun k t ht => (hb.2 k t ht).2⟩, hrange⟩
  · intro h m n _ _ L hL
    have h' := h m n (NeZero.pos m) (NeZero.pos n) L hL
    have hlog := logRatioAnalytic L hL
    refine ⟨?_, ⟨fun t ht => ⟨h'.1.1 t ht, (hlog t ht).deriv.differentiableAt⟩, ?_⟩, ?_⟩
    · intro t ht
      obtain ⟨ha,hpos⟩ := gammaGridAtPositive L hL 2 ht
      exact (ha.differentiableAt.hasDerivAt.log hpos.ne').deriv
    · intro k t ht
      exact ⟨(iteratedAnalytic (hlog t ht).deriv.deriv k).differentiableAt, h'.1.2.2.2 k t ht⟩
    · rw [entropyAsNaturalPower]
      exact h'.2

end Sub.S4028s13
