import Audit.A11188
import Audit.A11188s5
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11267

open Audit.A11188 Audit.A11188s5

open Finset Filter Set
open scoped RealInnerProductSpace Topology
variable {d : ℕ} {g h : V175 d → ℝ} {G : V175 d → V175 d} {L : ℝ} {S : Set (V175 d)}

theorem combo175 (u v : V175 d) (t : ℝ) :
    ‖(1-t) • u + t • v‖^2 =
      (1-t)*‖u‖^2 + t*‖v‖^2 - t*(1-t)*‖u-v‖^2 := by
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,norm_sub_sq_real]
  ring

theorem strong175 (hc : ConvexOn ℝ S h) (z y : V175 d)
    (hz : z ∈ S) (hm : ∀ w ∈ S, q175 h L y z ≤ q175 h L y w) (w : V175 d) (hw : w ∈ S) :
    q175 h L y z + L/2*‖z-w‖^2 ≤ q175 h L y w := by
  let f := fun t : ℝ => q175 h L y z + L/2*(1-t)*‖z-w‖^2
  have c : Continuous f := by
    unfold f
    exact continuous_const.add ((continuous_const.mul (continuous_const.sub continuous_id)).mul
      continuous_const)
  have b : f 0 ≤ q175 h L y w := by
    apply le_of_tendsto (c.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht h1
    change 0 < t at ht
    have ha : 0 ≤ 1-t := by linarith
    have he : 1-t+t = 1 := by ring
    have a := hm _ (hc.1 hz hw ha ht.le he)
    have b := hc.2 hz hw ha ht.le he
    simp only [smul_eq_mul] at b
    unfold q175 at a
    have co : (1-t) • z + t • w - y = (1-t) • (z-y) + t • (w-y) := by module
    rw [co,combo175,sub_sub_sub_cancel_right] at a
    apply le_of_mul_le_mul_left _ ht
    unfold f q175
    linarith only [a,b]
  simpa [f] using b

theorem balance175 (x t z w : V175 d) :
    (‖x-z‖^2 - ‖t-z‖^2 + ‖w-t‖^2) =
      2 * ⟪z-w,t-x⟫ + ‖w-x‖^2 := by
  simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right,real_inner_comm z t,real_inner_comm z x]
  ring

theorem prox175 (hc : ConvexOn ℝ S h) (hl : 0 < L) (x z : V175 d) (ε : ℝ)
    (hx : x ∈ S) (hwit : ∃ w ∈ S, (∀ t ∈ S, q175 h L z w ≤ q175 h L z t) ∧
       q175 h L z x ≤ ε + q175 h L z w) :
    ∃ f : V175 d, ‖f‖ ≤ Real.sqrt (2*ε/L) ∧ sub175 S h ε x (L • (z - x - f)) := by
  obtain ⟨w,hw,hm,hb⟩ := hwit
  have hgap := strong175 hc w z hw hm x hx
  refine ⟨w-x,Real.le_sqrt_of_sq_le ?_,?_⟩
  · apply (le_div_iff₀ hl).mpr
    linarith only [hb,hgap]
  rw [sub_sub_sub_cancel_right]
  intro t ht
  have hs := strong175 hc w z hw hm t ht
  have eq := congrArg (fun θ : ℝ => L/2 * θ) (balance175 x t z w)
  have pos : 0 ≤ L * ‖w-x‖^2 := by positivity
  unfold q175 at hb hs
  rw [real_inner_smul_left]
  linarith only [hb,hs,eq,pos]

open Audit.A11188 Audit.A11188s5
open scoped RealInnerProductSpace
open Set
variable {d : ℕ}
noncomputable def smooth175 (L : ℝ) (c z : V175 d) := L/2 * ‖z-c‖^2

theorem grad175 (L : ℝ) (c z : V175 d) :
    HasGradientAt (smooth175 L c) (L • (z-c)) z := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have a := ((hasFDerivAt_id z).sub_const c).norm_sq.const_mul (L/2)
  convert a using 1 <;> try rfl
  ext w
  simp [InnerProductSpace.toDual_apply_apply]
  ring

theorem smoothCv175 {L : ℝ} (hl : 0 < L) (c : V175 d) :
    ConvexOn ℝ Set.univ (smooth175 L c) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb e
  have he : a = 1-b := by linarith
  subst a
  have en : (1-b) • x + b • y - c = (1-b) • (x-c) + b • (y-c) := by module
  simp only [smooth175,smul_eq_mul]
  rw [en,combo175]
  linarith only [show 0 ≤ L * (b*(1-b))*‖(x-c)-(y-c)‖^2 by positivity]

theorem solution : Audit.A11188.claim_5 ↔ Audit.A11188s5.claim_1 := by
  constructor
  · intro h d S g u G L xopt y x e ε hl _ _ _ _ hc _ _ _ _ hx hw
    have p := h d L ε S u (y - (1/L) • (G y + e)) x hl hc hx hw
    rw [sub_right_comm y] at p
    exact p
  · intro h d L ε C u c x hl hc hx hw
    by_cases ho : ∀ a : ℝ, IsClosed {t | t ∈ C ∧ u t ≤ a}
    · obtain ⟨p,hp,hm,hb⟩ := hw
      have he : 0 ≤ ε := by linarith only [hm x hx,hb]
      have hg : ∀ t v : V175 d, ‖L • (t-c) - L • (v-c)‖ ≤ L * ‖t-v‖ := by
        intro t v
        rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg hl.le]
      have hu := h d C (smooth175 L c) u (fun t => L • (t-c)) L p c x 0 ε hl
        (smoothCv175 hl c) (grad175 L c) hg ⟨x,hx⟩ hc ho hp hm he hx
      simp only [sub_self,smul_zero,add_zero,sub_zero] at hu
      exact hu ⟨p,hp,hm,hb⟩
    · exact prox175 hc hl x c ε hx hw

end Sub.S11267
