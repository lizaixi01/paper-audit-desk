import Audit.A11188
import Audit.A11188s3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11226

open Audit.A11188 Audit.A11188s3
open Finset Filter Set
open scoped RealInnerProductSpace Topology
variable {d : ℕ} {g h : Vec1 d → ℝ} {G : Vec1 d → Vec1 d} {L : ℝ} {S : Set (Vec1 d)}
variable {μ a : ℝ}

theorem cv166 (P : PGData (Vec1 d)) : ConvexOn ℝ Set.univ P.g := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb he
  let z := a • x + b • y
  have hu := mul_le_mul_of_nonneg_left (P.support z x) ha
  have hv := mul_le_mul_of_nonneg_left (P.support z y) hb
  have w : a * ⟪P.G z,x-z⟫ + b * ⟪P.G z,y-z⟫ = 0 := by
    rw [←real_inner_smul_right,←real_inner_smul_right,←inner_add_right,smul_sub,smul_sub,
      sub_add_sub_comm,←add_smul,he,one_smul]
    change ⟪P.G z,z-z⟫ = 0
    simp
  change P.g z ≤ a * P.g x + b * P.g y
  linarith only [w,hu,hv,congrArg (fun r : ℝ => r * P.g z) he]

theorem step166 (P : PGData (Vec1 d)) (x v e : Vec1 d) (ε : ℝ) :
    P.step x e v ε ↔ step1 P.C P.h P.G P.L x v e ε := by
  constructor
  · intro h
    refine ⟨?_,h⟩
    obtain ⟨hv,_,_,hm,he⟩ := h
    linarith only [hm v hv, he]
  · exact fun h => h.2

theorem chain166 (hg : ∀ x, HasGradientAt g (G x) x) (x u : Vec1 d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => g (x + s • u)) ⟪G (x + t • u), u⟫ t := by
  have h : HasDerivAt (fun s : ℝ => x + s • u) u t := by
    simpa using (((hasDerivAt_id' t).smul_const u).const_add x)
  exact (hg _).hasFDerivAt.comp_hasDerivAt t h

theorem high166 (hg : ∀ x, HasGradientAt g (G x) x)
    (hl : ∀ x y, ‖G x - G y‖ ≤ L * ‖x-y‖)
    (x w : Vec1 d) : g w ≤ g x + ⟪G x,w-x⟫ + L/2 * ‖w-x‖^2 := by
  let u := w-x
  let f := fun t : ℝ => g (x + t • u) - t^2 * (L/2 * ‖u‖^2)
  let df := fun t : ℝ => ⟪G (x+t•u),u⟫ - 2*t*(L/2 * ‖u‖^2)
  have der (t) : HasDerivAt f (df t) t := by
    simpa [f,df] using! (chain166 hg x u t).sub (((hasDerivAt_id' t).pow 2).mul_const (L/2 * ‖u‖^2))
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (der t).continuousAt
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope f df zero_lt_one cf.continuousOn
    (fun t _ => der t)
  have b := le_trans (le_abs_self _) (abs_real_inner_le_norm (G (x+t•u) - G x) u)
  have hi := b.trans (mul_le_mul_of_nonneg_right (hl _ _) (norm_nonneg u))
  rw [inner_sub_left,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1] at hi
  have eqw : x + (1:ℝ) • u = w := by simp [u]
  simp only [f,df,eqw,one_pow,one_mul,zero_smul,add_zero,zero_pow (by decide : 2 ≠ 0),
    zero_mul,sub_zero,div_one] at eq
  change g w ≤ g x + ⟪G x,u⟫ + L/2 * ‖u‖^2
  linarith

theorem combo166 (u v : Vec1 d) (t : ℝ) :
    ‖(1-t) • u + t • v‖^2 =
      (1-t)*‖u‖^2 + t*‖v‖^2 - t*(1-t)*‖u-v‖^2 := by
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,norm_sub_sq_real]
  ring

theorem strong166 (hc : ConvexOn ℝ S h) (z y : Vec1 d)
    (hz : z ∈ S) (hm : ∀ w ∈ S, prox1 h L y z ≤ prox1 h L y w) (w : Vec1 d) (hw : w ∈ S) :
    prox1 h L y z + L/2*‖z-w‖^2 ≤ prox1 h L y w := by
  let f := fun t : ℝ => prox1 h L y z + L/2*(1-t)*‖z-w‖^2
  have c : Continuous f := by
    unfold f
    exact continuous_const.add ((continuous_const.mul (continuous_const.sub continuous_id)).mul
      continuous_const)
  have b : f 0 ≤ prox1 h L y w := by
    apply le_of_tendsto (c.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht h1
    change 0 < t at ht
    have ha : 0 ≤ 1-t := by linarith
    have he : 1-t+t = 1 := by ring
    have a := hm _ (hc.1 hz hw ha ht.le he)
    have b := hc.2 hz hw ha ht.le he
    simp only [smul_eq_mul] at b
    unfold prox1 at a
    have co : (1-t) • z + t • w - y = (1-t) • (z-y) + t • (w-y) := by module
    rw [co,combo166,sub_sub_sub_cancel_right] at a
    apply le_of_mul_le_mul_left _ ht
    unfold f prox1
    linarith only [a,b]
  simpa [f] using b

theorem offset166 (h : Vec1 d → ℝ) (hl : 0 < L) (x v p : Vec1 d) :
    prox1 h L (x - (1/L) • p) v =
      L/2 * ‖v-x‖^2 + ⟪p,v-x⟫ + L/2 * ‖(1/L) • p‖^2 + h v := by
  rw [prox1,show v-(x-(1/L) • p)=v-x+(1/L) • p by abel,norm_add_sq_real,real_inner_smul_right,
    real_inner_comm p (v-x)]
  field_simp

theorem charge166 {a v w : Vec1 d} {ε : ℝ} (hl : 0 < L) (he : 0 ≤ ε)
    (hz : L/2 * ‖a-v‖^2 ≤ ε) :
    L/2 * ‖v-w‖^2 ≤ L/2 * ‖a-w‖^2 + L * Real.sqrt (2*ε/L) * ‖v-w‖ := by
  have e : ‖a-v‖ ≤ Real.sqrt (2*ε/L) := by
    have ee : ‖a-v‖^2 ≤ 2*ε/L := (le_div_iff₀ hl).mpr (by linarith)
    nlinarith only [ee,Real.sq_sqrt (show 0 ≤ 2*ε/L by positivity),
      Real.sqrt_nonneg (2*ε/L)]
  have ineq := (neg_le_abs ⟪a-v,v-w⟫).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right e (norm_nonneg _)))
  have b : ‖v-w‖^2 ≤ ‖a-w‖^2 + 2 * Real.sqrt (2*ε/L) * ‖v-w‖ := by
    have eq := norm_add_sq_real (a-v) (v-w)
    rw [sub_add_sub_cancel] at eq
    linarith [sq_nonneg ‖a-v‖]
  linarith only [mul_le_mul_of_nonneg_left b hl.le]

theorem model166 (hc : ConvexOn ℝ S h) (hl : 0 < L)
    (x v e w : Vec1 d) (ε : ℝ) (hw : w ∈ S) (st : step1 S h G L x v e ε) :
    h v - h w + ⟪G x, v-w⟫ + L/2*‖v-x‖^2 + L/2*‖v-w‖^2 ≤
      L/2*‖w-x‖^2 + ε + (‖e‖ + L * Real.sqrt (2*ε/L)) * ‖v-w‖ := by
  let y := x - (1/L) • (G x + e)
  obtain ⟨he,hv,z,hz,hm,ha⟩ := st
  have dist : L/2 * ‖z-v‖^2 ≤ ε := by linarith only [ha,strong166 hc z y hz hm v hv]
  have near := charge166 (a := z) (v := v) (w := w) hl he dist
  have gt : prox1 h L y v + L/2*‖z-w‖^2 ≤ ε + prox1 h L y w := by
    linarith only [ha,strong166 hc z y hz hm w hw]
  unfold y at gt
  rw [offset166 _ hl,offset166 _ hl] at gt
  have dot : -⟪e,v-w⟫ ≤ ‖e‖ * ‖v-w‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  simp only [inner_add_left,inner_sub_right] at gt dot ⊢
  linarith only [near,gt,dot]


theorem replace4 {ε : ℝ} (hl : 0<L) : L*Real.sqrt (2*ε/L) = Real.sqrt (2*L*ε) := by
  rw [←Real.sqrt_sq hl.le,←Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hl.le]
  congr 1
  field_simp

theorem endpoint4 (grad : ∀ x, HasGradientAt g (G x) x)
    (lip : ∀ x y, ‖G x - G y‖ ≤ L * ‖x-y‖)
    (strong : ∀ y z, g y + ⟪G y, z-y⟫ + L/2*‖z-y‖^2 ≤ g z) (hc : ConvexOn ℝ S h) (hl : 0 < L)
    (x w v e : Vec1 d) (ε : ℝ) (hw : w ∈ S) (st : step1 S h G L x v e ε) :
    g v + h v - (g w + h w) ≤ ε + (‖e‖ + Real.sqrt (2*L*ε))^2 / (2*L) := by
  let E := ‖e‖ + Real.sqrt (2*L*ε)
  have c := strong x w
  have hi := high166 grad lip x v
  have mo := model166 hc hl x v e w ε hw st
  rw [replace4 hl] at mo
  simp only [inner_sub_right] at hi c mo
  have eq : g v + h v - (g w + h w) + L/2 * ‖v-w‖^2 ≤ ε + E*‖v-w‖ := by
    unfold E
    linarith only [hi,c,mo]
  have b : g v + h v - (g w + h w) ≤ ε + E^2 / (2*L) := by
    apply sub_le_iff_le_add'.mp
    apply (le_div_iff₀ (by positivity : 0 < 2*L)).mpr
    linarith only [mul_le_mul_of_nonneg_left eq hl.le,sq_nonneg (L*‖v-w‖ - E)]
  exact b

theorem firstSum168 (L q : ℝ) (e : ℕ → Vec1 d) (ε : ℕ → ℝ) (k : ℕ) :
    A4 L q e ε k = ∑ i ∈ range k, (Real.sqrt q ^ (i + 1))⁻¹ * pg_mag L (e (i+1)) (ε (i+1)) := by
  unfold A4 pg_mag
  apply sum_congr rfl
  intro i _
  rw [div_eq_mul_inv,mul_comm]
theorem secondSum168 (q : ℝ) (ε : ℕ → ℝ) (k : ℕ) :
    B4 q ε k = ∑ i ∈ range k, (q ^ (i + 1))⁻¹ * ε (i+1) := by
  unfold B4
  apply sum_congr rfl
  intro i _
  rw [div_eq_mul_inv,mul_comm]

theorem solution : Audit.A11188.claim_3 ↔ Audit.A11188s3.claim_1 := by
  classical
  constructor
  · intro H d S g h G L μ w x e ε pos pm small _ hg hl strong _ cv lc hw opt a q st k hk
    have sup (y z) : g y + ⟪G y,z-y⟫ ≤ g z := by
      exact le_trans (le_add_of_nonneg_right (by positivity)) (strong y z)
    let P : PGData (Vec1 d) := ⟨g,G,h,S,L,w,pos,hg,hl,sup,cv,lc,hw,opt⟩
    refine ⟨?_,?_⟩
    · have m := (st (k-1)).2.1
      rwa [Nat.sub_add_cancel hk] at m
    intro hv
    have r := (H d P x e ε μ ⟨pm,strong⟩ small.le
      (fun i => (step166 P _ _ _ _).mpr (st i)) k hk).1 small
    unfold PGData.with_initial at r
    simp only [show x 0 ∈ P.C from hv, if_true, WithTop.coe_le_coe] at r
    rw [firstSum168,secondSum168]
    exact r
  · intro H d P x e ε μ strong le a q st k hk
    have c (i) : step1 P.C P.h P.G P.L (look4 x a i) (x (i+1)) (e (i+1)) (ε (i+1)) :=
      (step166 P _ _ _ _).mp (st i)
    constructor
    · intro small
      unfold PGData.with_initial
      split
      next hv =>
        have r := (H d P.C P.g P.h P.G P.L μ P.u x e ε P.pos strong.1 small (cv166 P)
          P.grad P.lip strong.2 ⟨P.u,P.feasible⟩ P.convex P.lsc P.feasible P.minimum c k hk).2 hv
        rw [firstSum168,secondSum168] at r
        exact WithTop.coe_le_coe.mpr r
      next => exact le_top
    · intro eq
      subst μ
      have m := c (k-1)
      rw [Nat.sub_add_cancel hk] at m
      exact endpoint4 P.grad P.lip strong.2 P.convex P.pos _ _ _ _ _ P.feasible m

end Sub.S11226
