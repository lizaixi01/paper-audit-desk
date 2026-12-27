import Audit.A2678
import Audit.A2678s13
import Mathlib.Analysis.Normed.Module.Convex

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9968

open Audit.A2678 Audit.A2678s13
open Polynomial Set

theorem sweepConvex (A : Set ℂ) (d : ℕ) (lam : ℂ) (hA : Convex ℝ A) :
    Convex ℝ (SweptRegion A d lam) := by
  rintro x ⟨u,hu,s,hs,hs',rfl⟩ y ⟨v,hv,t,ht,ht',rfl⟩ a b ha hb hab
  refine ⟨a • u + b • v,hA hu hv ha hb hab,a*s + b*t, by positivity, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hs' ha,mul_le_mul_of_nonneg_left ht' hb]
  · simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    ring

theorem ballDescription (c : ℂ) (r : ℝ) :
    Metric.closedBall c r = {z : ℂ | ‖z-c‖ ≤ r} := by
  ext z
  simp only [Metric.mem_closedBall, mem_setOf_eq, dist_eq_norm]

theorem boundedRoots (q : Polynomial ℂ) (hq : q ≠ 0) (a : ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℂ, q.eval x = 0 → ‖a*x‖ ^ 2 ≤ M := by
  classical
  refine ⟨∑ x ∈ q.roots.toFinset, ‖a*x‖ ^ 2, Finset.sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩
  intro x hx
  exact Finset.single_le_sum (f := fun y => ‖a*y‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hx))

theorem translatedSq (w : ℂ) (t : ℝ) :
    ‖w + (t : ℂ)‖ ^ 2 = ‖w‖ ^ 2 + 2 * t * w.re + t ^ 2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem approxPlane (q : Polynomial ℂ) (hq : q ≠ 0)
    (a : ℂ) (b : ℝ) (ha : a ≠ 0)
    (hroot : ∀ z : ℂ, q.eval z = 0 → (a*z).re ≤ b)
    (e : ℝ) (he : 0 < e) :
    ∃ c : ℂ, ∃ r : ℝ, 0 ≤ r ∧
      (∀ z : ℂ, q.eval z = 0 → z ∈ Metric.closedBall c r) ∧
      (∀ z : ℂ, z ∈ Metric.closedBall c r → (a*z).re ≤ b+e) := by
  obtain ⟨M,hM,hM'⟩ := boundedRoots q hq a
  let t : ℝ := M/e + |b| + 1
  have ht' : 0 ≤ M/e := div_nonneg hM he.le
  have ht : 0 ≤ t := by unfold t; positivity
  have hr : 0 ≤ t+(b+e) := by unfold t; linarith [neg_le_abs b]
  have hMt : M ≤ t*e := by
    apply (div_le_iff₀ he).mp
    unfold t
    linarith [abs_nonneg b]
  have hh : ∀ z : ℂ, z ∈ Metric.closedBall (-(t : ℂ) / a) ((t+(b+e))/‖a‖) ↔
      ‖a*z + (t : ℂ)‖ ≤ t+(b+e) := by
    intro z
    rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ (norm_pos_iff.mpr ha),
      mul_comm, ← norm_mul, mul_sub, mul_div_cancel₀ _ ha, sub_neg_eq_add]
  refine ⟨-(t : ℂ)/a, (t+(b+e))/‖a‖, div_nonneg hr (norm_nonneg _), ?_, ?_⟩
  · intro z hz
    apply (hh z).mpr
    apply (sq_le_sq₀ (norm_nonneg _) hr).mp
    rw [translatedSq]
    nlinarith [hM' z hz, mul_le_mul_of_nonneg_left (hroot z hz) ht, sq_nonneg (b+e)]
  · intro z hz
    have hn := (Complex.re_le_norm (a*z+(t:ℂ))).trans ((hh z).mp hz)
    rw [Complex.add_re,Complex.ofReal_re] at hn
    linarith

theorem sweptPlane (ass : Audit.A2678s13.claim_1)
    (q : Polynomial ℂ) (hq : q ≠ 0) (a : ℂ) (b : ℝ) (ha : a ≠ 0)
    (hroot : ∀ z : ℂ, q.eval z = 0 → (a*z).re ≤ b)
    (lam z : ℂ) (hz : eval z (q - C lam * q.derivative) = 0) :
    z ∈ SweptRegion {w : ℂ | (a*w).re ≤ b} q.natDegree lam := by
  let h : ℂ := (q.natDegree : ℂ) * lam
  have hle : (a*z).re ≤ b + max 0 (a*h).re := by
    by_contra! hn
    let e : ℝ := ((a*z).re - (b + max 0 (a*h).re))/2
    have he : 0 < e := by unfold e; linarith
    obtain ⟨c,r,hr,h1,h2⟩ := approxPlane q hq a b ha hroot e he
    obtain ⟨u,hu,t,ht,ht',hzt⟩ := ass q.natDegree q _ lam ⟨c,r,hr,rfl⟩ rfl h1 z hz
    have hval : (a*z).re = (a*u).re + t*(a*h).re := by
      have heq : a*z = a*u + (t:ℂ)*(a*h) := by rw [hzt]; dsimp [h]; ring
      rw [heq, Complex.add_re, Complex.re_ofReal_mul]
    have hb : t*(a*h).re ≤ max 0 (a*h).re :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht).trans
        (mul_le_of_le_one_left (le_max_left _ _) ht')
    have hc := h2 u hu
    unfold e at hc
    linarith
  by_cases hp : (a*h).re ≤ 0
  · rw [max_eq_left hp,add_zero] at hle
    exact ⟨z,hle,0,le_rfl,zero_le_one,by simp⟩
  · rw [max_eq_right (le_of_not_ge hp)] at hle
    refine ⟨z-h,?_,1,zero_le_one,le_rfl,by dsimp [h]; simp⟩
    change (a*(z-h)).re ≤ b
    rw [mul_sub, Complex.sub_re]
    linarith

theorem exteriorSweep (z c : ℂ) (r : ℝ) (hr : 0 ≤ r) (n : ℕ) (lam : ℂ) :
    z ∈ convexHull ℝ (SweptRegion {u : ℂ | r ≤ ‖u-c‖} n lam) := by
  let w : ℂ := ((r + ‖z-c‖ : ℝ) : ℂ)
  have hw : ‖w‖ = r + ‖z-c‖ := by
    exact (Complex.norm_real _).trans (Real.norm_of_nonneg (add_nonneg hr (norm_nonneg _)))
  have aux (u : ℂ) (hu : ‖u‖ = r + ‖z-c‖) :
      z + u ∈ convexHull ℝ (SweptRegion {x : ℂ | r ≤ ‖x-c‖} n lam) := by
    apply subset_convexHull
    refine ⟨z+u,?_,0,le_rfl,zero_le_one,by simp⟩
    change r ≤ ‖z+u-c‖
    have hi := norm_sub_le (z+u-c) (z-c)
    rw [show z+u-c-(z-c) = u by ring, hu] at hi
    linarith
  have mid := convex_convexHull ℝ (SweptRegion {u : ℂ | r ≤ ‖u-c‖} n lam)
    (aux w hw) (aux (-w) (by rw [norm_neg,hw]))
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  convert mid using 1
  simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

theorem sweepHull (A : Set ℂ) (q : Polynomial ℂ) (lam : ℂ) :
    {w : ℂ | ∃ a ∈ A, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        w = a + (t : ℂ) * q.natDegree * lam} = SweptRegion A q.natDegree lam := by
  simp only [SweptRegion,mul_assoc]

theorem solution : Audit.A2678.claim_13 ↔ Audit.A2678s13.claim_1 := by
  constructor
  · rintro orig d q A lam ⟨c,r,hr,rfl⟩ rfl roots z hz
    have hq : q ≠ 0 := by
      rintro rfl
      have bad := roots (c + ((r+1:ℝ):ℂ)) (by simp)
      rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,
        Real.norm_of_nonneg (by linarith : 0 ≤ r + 1)] at bad
      linarith
    have h := orig q (Metric.closedBall c r) hq (Or.inl ⟨c,r,hr,ballDescription c r⟩)
      roots lam z (by simpa using hz)
    rw [sweepHull,(sweepConvex _ _ _ (convex_closedBall c r)).convexHull_eq] at h
    exact h
  · intro alt q A hq hc roots lam z hz
    have hzero : eval z (q - C lam * q.derivative) = 0 := by simpa using hz
    rw [sweepHull]
    rcases hc with ⟨c,r,hr,rfl⟩|⟨a,b,ha,rfl⟩|⟨c,r,hr,rfl⟩
    · apply subset_convexHull
      exact alt _ q _ lam ⟨c,r,hr,(ballDescription c r).symm⟩ rfl roots z hzero
    · apply subset_convexHull
      exact sweptPlane alt q hq a b ha roots lam z hzero
    · exact exteriorSweep z c r hr q.natDegree lam

end Sub.S9968
