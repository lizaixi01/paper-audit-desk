import Mathlib
import Audit.A3679

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6192

open Audit.A3679
open scoped RealInnerProductSpace

private lemma convex_from_gradient {d : ℕ} {f : ClientVector d → ℝ}
    {g : ClientVector d → ClientVector d} {m : ℝ} (hf : fedGradient f g)
    (hm : 0 ≤ m) (hg : fedMonotonicity g m) : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let v := y - x
  let φ := fun t : ℝ => f (x + t • v)
  have hd (t : ℝ) : HasDerivAt φ ⟪g (x + t • v), v⟫ t := by
    have h := (hf (x + t • v)).comp_hasDerivAt t (fedLineDerivative x v t)
    exact h
  have hdiff : Differentiable ℝ φ := fun t => (hd t).differentiableAt
  have hmono : Monotone (deriv φ) := by
    apply monotone_iff_forall_lt.mpr
    intro s t h
    have hgrad := hg (x + s • v) (x + t • v)
    have hp := (mul_nonneg hm (sq_nonneg _)).trans hgrad
    rw [add_sub_add_left_eq_sub, ← sub_smul, real_inner_smul_left,
      real_inner_comm, inner_sub_left] at hp
    rw [(hd s).deriv, (hd t).deriv]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp (sub_pos.mpr h))
  have hc : ConvexOn ℝ Set.univ φ := MonotoneOn.convexOn_of_deriv convex_univ
    hdiff.continuous.continuousOn hdiff.differentiableOn (hmono.monotoneOn _)
  have bound := hc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
  have hx : x + b • v = a • x + b • y := by
    rw [show a = 1 - b by linarith, sub_smul, one_smul]
    unfold v
    rw [smul_sub]
    abel
  have hy : x + v = y := by simp [v]
  simpa only [φ, smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, one_smul,
    add_zero, hx, hy] using bound

theorem solution : Audit.A3679.claim_6 := by
  intro d F g μ Lm z hF hH _ hμ
  constructor
  · exact convex_from_gradient (fedProxDerivative F g hF μ z)
      (sub_nonneg.mpr hμ) (fedProxMonotone hH z)
  · intro hc x y a b ha hb hab
    have hf := hc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hf
    have he : a • x + b • y - z = a • (x - z) + b • (y - z) := by
      rw [smul_sub, smul_sub]
      have hz : a • z + b • z = z := by rw [← add_smul, hab, one_smul]
      calc
        _ = a • x + b • y - (a • z + b • z) := by rw [hz]
        _ = _ := by abel
    have hq : ‖a • x + b • y - z‖^2 =
        a*‖x-z‖^2 + b*‖y-z‖^2 - a*b*‖x-y‖^2 := by
      rw [he, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
        abs_of_nonneg hb, show x-y = (x-z)-(y-z) by abel, norm_sub_sq_real (x-z) (y-z),
        show a = 1-b by linarith]
      ring
    unfold fedProx
    rw [hq]
    exact (add_le_add_left hf _).trans (le_of_eq (by ring))

end Sub.S6192
