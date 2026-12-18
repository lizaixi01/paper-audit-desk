import Mathlib
import Audit.A3728

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7387

open Audit.A3728
open scoped BigOperators RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma fedFirstOrder {H : V → ℝ} {h : V → V} {s : ℝ}
    (hgrad : fedGradient H h) (hmono : fedMonotonicity h s) (hs : 0 ≤ s) :
    ∀ x y : V, H x + ⟪h x, y-x⟫_ℝ ≤ H y := by
  intro x y
  let d := y-x
  let f := fun t : ℝ => H (x+t • d) - t*⟪h x,d⟫_ℝ
  have hderiv (t : ℝ) : HasDerivAt f (⟪h (x+t • d) - h x, d⟫_ℝ) t := by
    have h1 := (hgrad (x+t • d)).comp_hasDerivAt t (fedLineDerivative x d t)
    have h2 := (hasDerivAt_id' t).mul_const ⟪h x,d⟫_ℝ
    convert h1.sub h2 using 1
    · funext z
      simp [f]
    · simp only [innerSL_apply_apply, inner_sub_left, one_mul]
  have hnonneg : ∀ t ∈ Set.Ici (0:ℝ), 0 ≤ ⟪h (x+t • d) - h x, d⟫_ℝ := by
    intro t ht
    have hm := hmono x (x+t • d)
    rw [show x+t • d - x = t • d from by abel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Set.mem_Ici.mp ht), real_inner_smul_left] at hm
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with h0 | hpos
    · rw [← h0]
      simp
    · have hEq : s * (t * ‖d‖)^2 = t*(s*t*‖d‖^2) := by ring
      rw [hEq] at hm
      have hle : s*t*‖d‖^2 ≤ ⟪d, h (x+t • d) - h x⟫_ℝ := (mul_le_mul_iff_of_pos_left hpos).mp hm
      have hpos' : 0 ≤ s*t*‖d‖^2 := by positivity
      rw [real_inner_comm]
      linarith
  have hcont : ContinuousOn f (Set.Ici (0:ℝ)) :=
    (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici (0:ℝ))) :=
    fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
  have hmono01 : MonotoneOn f (Set.Ici (0:ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff (fun t ht => by
      rw [(hderiv t).deriv]
      exact hnonneg t (interior_subset ht))
  have h01 := hmono01 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  have h0 : f 0 = H x := by simp [f]
  have h1 : f 1 = H y - ⟪h x, y-x⟫_ℝ := by
    have he : x + d = y := by simp [d]
    simp [f, d, he]
  rw [h0, h1] at h01
  linarith

theorem solution : Audit.A3728.claim_6 := by
  intro d F g μ Lm z hF hH hLm hLmμ
  have hs : 0 ≤ μ - Lm := by linarith
  have hgradH : fedGradient (fedProx F μ z) (fedProxGrad g μ z) :=
    fun w => fedProxDerivative F g hF μ z w
  have hmonoH : fedMonotonicity (fedProxGrad g μ z) (μ - Lm) := fedProxMonotone hH z
  constructor
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    have hfo := fedFirstOrder hgradH hmonoH hs
    have hx := hfo (a • x + b • y) x
    have hy := hfo (a • x + b • y) y
    have hzero : a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) = 0 := by
      have h1 : a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) =
          (a • x + b • y) - (a • (a • x + b • y) + b • (a • x + b • y)) := by
        rw [smul_sub, smul_sub]
        abel
      have hz : a • (a • x + b • y) + b • (a • x + b • y) = a • x + b • y := by
        rw [← add_smul, hab, one_smul]
      rw [h1, hz, sub_self]
    have hinner : a*⟪fedProxGrad g μ z (a • x + b • y), x - (a • x + b • y)⟫_ℝ
        + b*⟪fedProxGrad g μ z (a • x + b • y), y - (a • x + b • y)⟫_ℝ = 0 := by
      have h := congrArg (fun v => ⟪fedProxGrad g μ z (a • x + b • y), v⟫_ℝ) hzero
      simp only [inner_zero_right] at h
      rwa [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h
    have hpx : ⟪fedProxGrad g μ z (a • x + b • y), x - (a • x + b • y)⟫_ℝ ≤
        fedProx F μ z x - fedProx F μ z (a • x + b • y) := by linarith [hx]
    have hpy : ⟪fedProxGrad g μ z (a • x + b • y), y - (a • x + b • y)⟫_ℝ ≤
        fedProx F μ z y - fedProx F μ z (a • x + b • y) := by linarith [hy]
    have hmul : a*⟪fedProxGrad g μ z (a • x + b • y), x - (a • x + b • y)⟫_ℝ
        + b*⟪fedProxGrad g μ z (a • x + b • y), y - (a • x + b • y)⟫_ℝ
        ≤ a*(fedProx F μ z x - fedProx F μ z (a • x + b • y))
          + b*(fedProx F μ z y - fedProx F μ z (a • x + b • y)) :=
      add_le_add (mul_le_mul_of_nonneg_left hpx ha) (mul_le_mul_of_nonneg_left hpy hb)
    have hA : 0 ≤ a*(fedProx F μ z x - fedProx F μ z (a • x + b • y))
        + b*(fedProx F μ z y - fedProx F μ z (a • x + b • y)) := by linarith [hinner, hmul]
    have hAA : a * fedProx F μ z (a • x + b • y) + b * fedProx F μ z (a • x + b • y)
        = fedProx F μ z (a • x + b • y) := by
      rw [← add_mul, hab, one_mul]
    have hA' : a*(fedProx F μ z x - fedProx F μ z (a • x + b • y))
        + b*(fedProx F μ z y - fedProx F μ z (a • x + b • y))
        = a*fedProx F μ z x + b*fedProx F μ z y - fedProx F μ z (a • x + b • y) := by
      calc a*(fedProx F μ z x - fedProx F μ z (a • x + b • y))
            + b*(fedProx F μ z y - fedProx F μ z (a • x + b • y))
          = (a*fedProx F μ z x + b*fedProx F μ z y)
            - (a*fedProx F μ z (a • x + b • y) + b*fedProx F μ z (a • x + b • y)) := by ring
        _ = a*fedProx F μ z x + b*fedProx F μ z y - fedProx F μ z (a • x + b • y) := by rw [hAA]
    rw [hA'] at hA
    simp only [smul_eq_mul]
    linarith [hA]
  · intro hconv
    intro x y a b ha hb hab
    have hFc := hconv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hFc
    have hz : a • z + b • z = z := by rw [← add_smul, hab, one_smul]
    have hsub : a • x + b • y - z = a • (x-z) + b • (y-z) := by
      calc a • x + b • y - z = a • x + b • y - (a • z + b • z) := by rw [hz]
        _ = a • (x-z) + b • (y-z) := by rw [smul_sub, smul_sub]; abel
    have hquad : ‖a • (x-z) + b • (y-z)‖^2 =
        a*‖x-z‖^2 + b*‖y-z‖^2 - a*b*‖x-y‖^2 := by
      have h1 : ‖a • (x-z) + b • (y-z)‖^2 =
          a^2*‖x-z‖^2 + b^2*‖y-z‖^2 + 2*(a*b)*⟪x-z,y-z⟫_ℝ := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
        ring
      have h2 : ‖x-y‖^2 = ‖x-z‖^2 + ‖y-z‖^2 - 2*⟪x-z,y-z⟫_ℝ := by
        have e : x-y = (x-z)-(y-z) := by abel
        rw [e, norm_sub_sq_real]
        ring
      rw [h1, h2]
      have hb' : b = 1-a := by linarith
      rw [hb']
      ring
    simp only [fedProx, smul_eq_mul]
    rw [hsub]
    have hq : μ/2*‖a • (x-z) + b • (y-z)‖^2 =
        μ/2*(a*‖x-z‖^2 + b*‖y-z‖^2 - a*b*‖x-y‖^2) := by rw [hquad]
    rw [hq]
    nlinarith [hFc]

end Sub.S7387
