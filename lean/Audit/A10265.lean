import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265

open Real Filter Topology MeasureTheory Matrix
open scoped BigOperators Matrix

abbrev Col (n : ℕ) := Fin n → ℝ
abbrev Design (n p : ℕ) := Matrix (Fin n) (Fin p) ℝ
variable {n p d m h k l : ℕ}

noncomputable def flow2 (τ s a b da db : ℝ) := τ*da = b*(s-a*b) ∧ τ*db = a*(s-a*b)
noncomputable def pairE (τ s a b : ℝ) := (s-a*b)^2/(2*τ)
noncomputable def trajectory (τ s : ℝ) (a b : ℝ → ℝ) :=
  ∀ t : ℝ, 0 ≤ t → ∃ da db,
    HasDerivAt a da t ∧ HasDerivAt b db t ∧ flow2 τ s (a t) (b t) da db

def claim_15 : Prop :=
  ∀ τ s a b da db : ℝ, 0 < τ →
  (flow2 τ s a b da db ↔
    HasDerivAt (fun x => pairE τ s x b) (-da) a ∧
    HasDerivAt (fun x => pairE τ s a x) (-db) b)
theorem prove_claim_15 : claim_15 := by
  intro τ s a b da db h
  have ha : HasDerivAt (fun x => pairE τ s x b) (-(b*(s-a*b)/τ)) a := by
    unfold pairE
    convert ((((hasDerivAt_id' a).mul_const b).const_sub s).pow 2).div_const (2*τ) using 1
    <;> norm_num <;> field_simp <;> ring
  have hb : HasDerivAt (fun x => pairE τ s a x) (-(a*(s-a*b)/τ)) b := by
    unfold pairE
    convert ((((hasDerivAt_id' b).const_mul a).const_sub s).pow 2).div_const (2*τ) using 1
    <;> norm_num <;> field_simp <;> ring
  constructor
  · rintro ⟨e,f⟩
    rw [show da = b*(s-a*b)/τ by rw [eq_div_iff h.ne']; linarith,
        show db = a*(s-a*b)/τ by rw [eq_div_iff h.ne']; linarith]
    exact ⟨ha,hb⟩
  · rintro ⟨e,f⟩
    have u := neg_injective (e.unique ha)
    have v := neg_injective (f.unique hb)
    rw [eq_div_iff h.ne'] at u v
    exact ⟨by linarith,by linarith⟩

def claim_17 : Prop :=
  ∀ (τ s : ℝ), 0 < τ →
    (∀ a b l : ℝ, l ≠ 0 → pairE τ s (l*a) (b/l) = pairE τ s a b) ∧
    ∀ a b : ℝ → ℝ, trajectory τ s a b →
    ∀ t : ℝ, 0 ≤ t → a t ^ 2 - b t ^ 2 = a 0 ^ 2 - b 0 ^ 2
theorem prove_claim_17 : claim_17 := by
  intro τ s h
  constructor
  · intro a b l hn
    rw [pairE,pairE,show l*a*(b/l) = a*b by field_simp]
  intro a b H t ht
  let F := fun x => a x ^ 2 - b x ^ 2
  have d (x : ℝ) (hx : 0 ≤ x) : HasDerivAt F 0 x := by
    obtain ⟨u,v,h1,h2,hu,hv⟩ := H x hx
    unfold F
    convert (h1.pow 2).sub (h2.pow 2) using 1
    norm_num
    apply mul_left_cancel₀ h.ne'
    linarith [congrArg (a x * ·) hu,congrArg (b x * ·) hv]
  have c : ContinuousOn F (Set.Ici 0) := fun x hx => (d x hx).continuousAt.continuousWithinAt
  have D : ∀ x ∈ interior (Set.Ici (0:ℝ)), HasDerivWithinAt F ((fun _ => (0:ℝ)) x) (interior (Set.Ici 0)) x :=
    fun x hx => (d x (interior_subset hx)).hasDerivWithinAt
  exact le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) c D (fun _ _ => le_rfl)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) c D (fun _ _ => le_rfl)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht)

def claim_19 : Prop :=
  ∀ (τ s : ℝ) (a b : ℝ → ℝ), 0 < τ → trajectory τ s a b →
  ∀ t : ℝ, 0 ≤ t → a t = b t →
    HasDerivAt (fun z => a z * b z) (2*(a t*b t)*(s-a t*b t)/τ) t
theorem prove_claim_19 : claim_19 := by
  intro τ s a b h H t ht hab
  obtain ⟨u,v,hu,hv,e,f⟩ := H t ht
  convert hu.mul hv using 1
  rw [div_eq_iff h.ne']
  all_goals rw [hab] at e f ⊢
  all_goals linarith [congrArg (b t * ·) e,congrArg (b t * ·) f]

def claim_16 : Prop :=
  ∀ (τ s : ℝ) (a b : ℝ → ℝ), 0 < τ → 0 < s → 0 < a 0 * b 0 → trajectory τ s a b →
  (a 0 * b 0 ≤ s → MonotoneOn (fun t => a t * b t) (Set.Ici 0)) ∧
  (s ≤ a 0 * b 0 → AntitoneOn (fun t => a t * b t) (Set.Ici 0)) ∧
  Tendsto (fun t => a t * b t) atTop (𝓝 s)

def claim_18 : Prop :=
  ∀ τ s : ℝ, 0 < τ → 0 < s →
  (∀ a b, flow2 τ s a b 0 0 ↔ a*b = s ∨ (a = 0 ∧ b = 0)) ∧
  ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → ∃ a b : ℝ → ℝ,
    trajectory τ s a b ∧ a 0 ^ 2 + b 0 ^ 2 < r^2 ∧
    ∃ t, 0 ≤ t ∧ ε^2 < a t ^ 2 + b t ^ 2

noncomputable def times (τ s x y : ℝ) := τ/(2*s) * Real.log (y*(s-x)/(x*(s-y)))
noncomputable def learnt (τ s x t : ℝ) := s * Real.exp (2*s*t/τ)/(Real.exp (2*s*t/τ)-1+s/x)

def claim_22 : Prop :=
  ∀ τ s x : ℝ, 0 < τ → 0 < x → x < s →
    learnt τ s x 0 = x ∧
    (∀ t, 0 ≤ t → 0 < learnt τ s x t ∧ learnt τ s x t < s ∧
      HasDerivAt (learnt τ s x) (2*learnt τ s x t*(s-learnt τ s x t)/τ) t) ∧
    StrictMonoOn (learnt τ s x) (Set.Ici 0) ∧
    Tendsto (learnt τ s x) atTop (𝓝 s)

theorem prove_claim_22 : claim_22 := by
  intro τ s x hτ hx h
  have hs := hx.trans h
  have hr : 1 < s/x := (one_lt_div hx).mpr h
  have pos (t : ℝ) : 0 < Real.exp (2*s*t/τ)-1+s/x := by
    linarith [Real.exp_pos (2*s*t/τ)]
  have hd (t : ℝ) : HasDerivAt (learnt τ s x)
      (2*learnt τ s x t*(s-learnt τ s x t)/τ) t := by
    have de := (((hasDerivAt_id' t).const_mul (2*s)).div_const τ).exp
    unfold learnt
    convert (de.const_mul s).div ((de.sub_const (1:ℝ)).add_const (s/x)) (pos t).ne' using 1
    have ht := pos t
    generalize Real.exp (2*s*t/τ) = z at ht ⊢
    generalize s/x = u at ht ⊢
    field_simp
    <;> ring
  have bounds (t : ℝ) : 0 < learnt τ s x t ∧ learnt τ s x t < s := by
    unfold learnt
    exact ⟨div_pos (mul_pos hs (Real.exp_pos _)) (pos t),
      (div_lt_iff₀ (pos t)).mpr (by linarith [mul_lt_mul_of_pos_left hr hs])⟩
  refine ⟨?_,fun t _ => ⟨(bounds t).1,(bounds t).2,hd t⟩,?_,?_⟩
  · simp only [learnt,mul_zero,zero_div,Real.exp_zero,mul_one,sub_self,zero_add]
    field_simp
  · intro t _ u _ htu
    rw [learnt,learnt,div_lt_div_iff₀ (pos t) (pos u)]
    have hh := Real.exp_lt_exp.mpr (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left htu (show 0 < 2*s by positivity)) hτ)
    linarith [mul_pos (mul_pos hs (sub_pos.mpr hr)) (sub_pos.mpr hh)]
  · have ht : Tendsto (fun t : ℝ => 2*s*t/τ) atTop atTop := by
      simp_rw [div_eq_mul_inv]
      exact Tendsto.atTop_mul_const (inv_pos.mpr hτ) (Tendsto.const_mul_atTop (by positivity) tendsto_id)
    have hz := tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp ht)
    have he : learnt τ s x = fun t => s/(1+(s/x-1)*(Real.exp (2*s*t/τ))⁻¹) := by
      funext t
      have e := Real.exp_pos (2*s*t/τ)
      have hz := sub_pos.mpr hr
      rw [learnt,div_eq_div_iff (pos t).ne' (by positivity : (1+(s/x-1)*(Real.exp (2*s*t/τ))⁻¹) ≠ 0)]
      field_simp
      <;> ring
    rw [he]
    have hw := (tendsto_const_nhds (x:=s)).div
      ((tendsto_const_nhds (x:=(1:ℝ))).add (hz.const_mul (s/x-1))) (by simp)
    simpa only [mul_zero,add_zero,div_one,Function.comp_def,Pi.div_def] using hw

def claim_20 : Prop :=
  ∀ τ s x y : ℝ, 0 < τ → 0 < x → x < y → y < s →
  τ * (∫ u in x..y, (1:ℝ)/(2*u*(s-u))) = times τ s x y ∧
    learnt τ s x (times τ s x y) = y

theorem prove_claim_20 : claim_20 := by
  intro τ s x y hτ hx hxy hy
  have hs := (hx.trans hxy).trans hy
  have hy0 := hx.trans hxy
  have hy' := sub_pos.mpr hy
  have hx' := sub_pos.mpr (hxy.trans hy)
  let F (u : ℝ) := (Real.log u - Real.log (s-u))/(2*s)
  let f (u : ℝ) := (1:ℝ)/(2*u*(s-u))
  have d (u : ℝ) (hu : u ∈ Set.Icc x y) : HasDerivAt F (f u) u := by
    have hu1 := hx.trans_le hu.1
    have hu2 := sub_pos.mpr (lt_of_le_of_lt hu.2 hy)
    unfold F f
    convert ((Real.hasDerivAt_log hu1.ne').sub
      (((hasDerivAt_id' u).const_sub s).log hu2.ne')).div_const (2*s) using 1
    <;> field_simp <;> ring
  have c : ContinuousOn f (Set.Icc x y) := by
    have ha : ContinuousOn (fun u : ℝ => 2*u*(s-u)) (Set.Icc x y) := by fun_prop
    apply ContinuousOn.div (continuousOn_const (c := (1:ℝ))) ha
    intro u hu
    exact (mul_pos (mul_pos (by norm_num) (hx.trans_le hu.1)) (sub_pos.mpr (hu.2.trans_lt hy))).ne'
  have q : 0 < y*(s-x)/(x*(s-y)) := by positivity
  constructor
  · have z := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy.le
      (fun z hz => (d z hz).continuousAt.continuousWithinAt)
      (fun z hz => d z ⟨hz.1.le,hz.2.le⟩)
      (c.intervalIntegrable_of_Icc hxy.le)
    change τ * (∫ u in x..y, f u) = _
    rw [z]
    unfold F times
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hy0.ne' hx'.ne',
      Real.log_mul hx.ne' hy'.ne']
    ring
  · unfold learnt times
    rw [show 2*s*(τ/(2*s)*Real.log (y*(s-x)/(x*(s-y))))/τ =
      Real.log (y*(s-x)/(x*(s-y))) by field_simp, Real.exp_log q]
    have hden : 0 < y*(s-x)/(x*(s-y))-1+s/x := by
      linarith [(one_lt_div hx).mpr (hxy.trans hy)]
    rw [div_eq_iff hden.ne']
    field_simp
    <;> ring

def claim_21 : Prop :=
  ∀ (τ s : ℝ), 0 < τ → 0 < s →
    Tendsto (fun e => times τ s e (s-e) / (τ/s*Real.log (s/e))) (𝓝[>] 0) (𝓝 1) ∧
    (∀ r : ℝ, s < r → ∀ᶠ e in 𝓝[>] (0:ℝ), times τ r e (r-e) < times τ s e (s-e)) ∧
    ∃ C e₀ : ℝ, 0 < C ∧ 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < e₀ → 2*e < s →
      |times τ s e (s-e)| ≤ C * (τ/s) * Real.log (s/e)

noncomputable def bigCoord (c z : ℝ) := √c * Real.cosh (z/2)
noncomputable def smallCoord (c z : ℝ) := √c * Real.sinh (z/2)
def chart (c z a b : ℝ) :=
  (a = bigCoord c z ∧ b = smallCoord c z) ∨ (b = bigCoord c z ∧ a = smallCoord c z)

theorem hypCoord {c : ℝ} (hc : 0 < c) (z : ℝ) :
    bigCoord c z ^ 2 - smallCoord c z ^ 2 = c ∧
    2 * bigCoord c z * smallCoord c z = c * Real.sinh z ∧
    bigCoord c z ^ 2 + smallCoord c z ^ 2 = c * Real.cosh z ∧ 0 < bigCoord c z := by
  have u := Real.sinh_two_mul (z/2)
  have v := Real.cosh_two_mul (z/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at u v
  unfold bigCoord smallCoord
  simp only [mul_pow,Real.sq_sqrt hc.le]
  refine ⟨?_,?_,?_,mul_pos (Real.sqrt_pos.mpr hc) (Real.cosh_pos _)⟩
  · rw [← mul_sub,Real.cosh_sq_sub_sinh_sq,mul_one]
  · rw [u]
    linarith [congrArg (fun t => t * Real.sinh (z/2) * Real.cosh (z/2)) (Real.sq_sqrt hc.le)]
  · rw [v];ring

def claim_44 : Prop :=
  (∀ c z : ℝ, 0 < c →
   bigCoord c z ^ 2 - smallCoord c z ^ 2 = c ∧
   smallCoord c z ^ 2 - bigCoord c z ^ 2 = -c ∧ 0 < bigCoord c z + smallCoord c z) ∧
  ∀ a b : ℝ, 0 < a+b → a^2 ≠ b^2 →
   ∃ z, chart |a^2-b^2| z a b

theorem prove_claim_44 : claim_44 := by
  have test (a b : ℝ) (hu : 0 < a+b) (h : b^2 < a^2) :
      ∃ z, a = bigCoord |a^2-b^2| z ∧ b = smallCoord |a^2-b^2| z := by
    have hc := sub_pos.mpr h
    rw [abs_of_pos hc]
    let z := 2 * Real.arsinh (b / √(a^2-b^2))
    have e : b = smallCoord (a^2-b^2) z := by
      unfold smallCoord z
      rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.sinh_arsinh,
        mul_div_cancel₀ _ (Real.sqrt_pos.mpr hc).ne']
    obtain ⟨h0,_,_,ha⟩ := hypCoord hc z
    have p : 0 < a := by nlinarith [mul_pos hu hu]
    refine ⟨z,?_,e⟩
    rw [← e] at h0
    nlinarith
  constructor
  · intro c z hc
    obtain ⟨h,_,_,ha⟩ := hypCoord hc z
    exact ⟨h,by linarith,by nlinarith⟩
  intro a b hu h
  rcases h.lt_or_gt with h|h
  · obtain ⟨z,hb,ha⟩ := test b a (by linarith) h
    rw [abs_sub_comm]
    exact ⟨z,Or.inr ⟨hb,ha⟩⟩
  obtain ⟨z,ha,hb⟩ := test a b hu h
  exact ⟨z,Or.inl ⟨ha,hb⟩⟩

def claim_45 : Prop :=
  ∀ (τ s : ℝ) (a b : ℝ → ℝ), 0 < τ → 0 < s → trajectory τ s a b →
    ∀ r : ℝ, (r = 1 ∨ r = -1) →
    (0 < r*(a 0 + b 0) ↔ ∃ x y, x*y = s ∧ 0 < r*x ∧ 0 < r*y ∧
      Tendsto a atTop (𝓝 x) ∧ Tendsto b atTop (𝓝 y))

def claim_46 : Prop :=
  ∀ c z a b : ℝ, 0 < c → chart c z a b →
    a*b = c * Real.sinh z ∧ a^2+b^2 = c * Real.cosh z
theorem refute_claim_46 : ¬ claim_46 := by
  intro h
  have he := (h 1 1 _ _ one_pos (Or.inl ⟨rfl,rfl⟩)).1
  linarith [(hypCoord one_pos 1).2.1,Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<1)]

def claim_47 : Prop :=
  ∀ τ s c z a b da db w : ℝ, 0 < τ → 0 < s → 0 < c →
    chart c z a b → flow2 τ s a b da db →
    da = b*w/2 → db = a*w/2 →
    τ*w = s - c * Real.sinh z
theorem refute_claim_47 : ¬ claim_47 := by
  intro h
  have z := h 1 1 1 0 1 0 0 1 2 one_pos one_pos one_pos
    (by norm_num [chart,bigCoord,smallCoord]) (by norm_num [flow2]) (by norm_num) (by norm_num)
  norm_num at z

noncomputable def primitive26 (s c z : ℝ) :=
  Real.log ((√(c^2+s^2)+c+s*Real.tanh (z/2))/(√(c^2+s^2)-c-s*Real.tanh (z/2)))
def claim_48 : Prop :=
  ∀ τ s c x y : ℝ, 0 < τ → 0 < s → 0 < c → x < y → c*Real.sinh y < s →
   τ * (∫ z in x..y, (1:ℝ)/(s-c*Real.sinh z)) =
    τ/√(c^2+s^2) * (primitive26 s c y - primitive26 s c x)

def angleFlow (τ s c : ℝ) (z : ℝ → ℝ) :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt z ((s-c*Real.sinh (z t))/τ) t

def claim_49 : Prop :=
  ∀ τ s c : ℝ, 0 < τ → 0 < s → 0 < c →
  let w := Real.arsinh (s/c)
  (∀ x, s-c*Real.sinh x = 0 ↔ x = w) ∧
   ∀ z : ℝ → ℝ, angleFlow τ s c z → z 0 ≠ w → ∀ t, 0 ≤ t → z t ≠ w

def claim_50 : Prop :=
  ∀ s c e z a b : ℝ, 0 < s → 0 < c → 0 < e → e < 1 → chart c z a b →
    Real.sinh z = (1-e)*s/c → a*b = (1-e)*s
theorem refute_claim_50 : ¬ claim_50 := by
  intro h
  let z := Real.arsinh (1/2)
  have hz : Real.sinh z = 1/2 := Real.sinh_arsinh _
  have u := h 1 1 (1/2) z _ _ one_pos one_pos (by norm_num) (by norm_num)
    (Or.inl ⟨rfl,rfl⟩) (by rw [hz];norm_num)
  linarith [(hypCoord one_pos z).2.1]


noncomputable def cutoff26 (τ s c x e : ℝ) :=
  τ/√(c^2+s^2) * (primitive26 s c (Real.arsinh ((1-e)*s/c)) - primitive26 s c x)
def claim_51 : Prop :=
  ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ τ s c x e : ℝ, 0 < τ → 0 < s → c = r*s → |x| < δ →
      0 < e → e < δ → e < 1 → c*Real.sinh x < (1-e)*s →
      |cutoff26 τ s c x e| ≤ C * (τ/s) * (1+Real.log (1/e))

noncomputable def omitProd (a : Col n) (i : Fin n) := ∏ j ∈ Finset.univ.erase i, a j
noncomputable def omitBoth (a : Col n) (i j : Fin n) := ∏ k ∈ (Finset.univ.erase i).erase j, a k
noncomputable def modeE (τ s : ℝ) (a : Col n) := (s - ∏ k, a k)^2/(2*τ)
noncomputable def printE (τ s : ℝ) (a : Col n) := (s - ∏ k, a k)/(2*τ)
noncomputable def force (τ s : ℝ) (a : Col n) (i : Fin n) :=
  (s - ∏ k, a k)*omitProd a i/τ
noncomputable def axis (a : Col n) (i : Fin n) (t : ℝ) : Col n := fun j => if j = i then t else a j
noncomputable def crossE (τ s : ℝ) (a : Col n) (i j : Fin n) :=
  omitProd a j * omitProd a i/τ - (s - ∏ k, a k)*omitBoth a i j/τ
noncomputable def diagE (τ : ℝ) (a : Col n) (i : Fin n) := (omitProd a i)^2/τ

theorem splitProd (a : Col n) (i : Fin n) : a i * omitProd a i = ∏ j, a j :=
  Finset.mul_prod_erase _ a (Finset.mem_univ _)
theorem axisProd (a : Col n) (i : Fin n) (x : ℝ) :
    (∏ k, axis a i x k) = x * omitProd a i := by
  rw [← splitProd _ i,show axis a i x i = x by simp [axis]]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [axis,(Finset.mem_erase.mp hj).1]
theorem printedDerivative (τ s : ℝ) (a : Col n) (i : Fin n) (x : ℝ) :
    HasDerivAt (fun t => printE τ s (axis a i t)) (-omitProd a i /(2*τ)) x := by
  simp only [printE,axisProd]
  simpa using (((hasDerivAt_id' x).mul_const (omitProd a i)).const_sub s).div_const (2*τ)

theorem actualDerivative (τ s : ℝ) (a : Col n) (i : Fin n) (h : 0 < τ) :
    HasDerivAt (fun t => modeE τ s (axis a i t)) (-force τ s a i) (a i) := by
  simp only [modeE,axisProd]
  unfold force
  rw [← splitProd a i]
  convert ((((hasDerivAt_id' (a i)).mul_const (omitProd a i)).const_sub s).pow 2).div_const (2*τ) using 1
  <;> norm_num <;> field_simp <;> ring

def claim_25 : Prop :=
  ∀ (n : ℕ) (a : Col n) (i j : Fin n) (τ s r : ℝ), i ≠ j → 0 < τ → r ≠ 0 →
    modeE τ s (axis (axis a i (r*a i)) j (a j/r)) = modeE τ s a ∧
    2*a i*force τ s a i - 2*a j*force τ s a j = 0
theorem prove_claim_25 : claim_25 := by
  intro n a i j τ s r hij ht hr
  have ei : omitProd a i = a j * omitBoth a i j :=
    (Finset.mul_prod_erase _ a (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩)).symm
  have ej : omitProd (axis a i (r*a i)) j = r*a i * omitBoth a i j := by
    unfold omitProd omitBoth
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩),
      Finset.erase_right_comm]
    simp only [axis,if_true]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
  constructor
  · unfold modeE
    rw [axisProd,ej,← splitProd a i,ei]
    field_simp
    <;> ring
  unfold force
  have e := (splitProd a i).trans (splitProd a j).symm
  field_simp
  <;> linarith [congrArg (fun x => (s - ∏ k, a k)*x) e]

def claim_53 : Prop :=
  ∀ (n : ℕ) (a : Col n) (τ s : ℝ), 2 ≤ n → 0 < τ → 0 < s →
    ∀ i, HasDerivAt (fun t => printE τ s (axis a i t)) (-force τ s a i) (a i)

def claim_54 : Prop :=
  ∀ (n : ℕ) (a : Col n) (τ s : ℝ), 2 ≤ n → 0 < τ → 0 < s →
    ∀ i, deriv (fun t => printE τ s (axis a i t)) (a i) =
      -(1/τ)*(s - ∏ k, a k)*omitProd a i

theorem refute_claim_53 : ¬ claim_53 := by
  intro h
  have e := (h 2 (fun _ => 1) 1 1 le_rfl one_pos one_pos 0).unique
    (printedDerivative 1 1 (fun _ : Fin 2 => 1) 0 1)
  norm_num [omitProd,force,Fin.prod_univ_two] at e
theorem refute_claim_54 : ¬ claim_54 := by
  intro h
  have e := h 2 (fun _ => 1) 1 1 le_rfl one_pos one_pos 0
  rw [(printedDerivative 1 1 (fun _ : Fin 2 => 1) 0 1).deriv] at e
  norm_num [omitProd,Fin.prod_univ_two] at e

noncomputable def entryE (τ s : ℝ) (a : Col n) (i j : Fin n) :=
  deriv (fun t => deriv (fun u => printE τ s (axis (axis a j t) i u)) (axis a j t i)) (a j)
def claim_55 : Prop :=
  ∀ (n : ℕ) (a : Col n) (τ s : ℝ), 2 ≤ n → 0 < τ → 0 < s →
    ∀ i j : Fin n, i ≠ j → entryE τ s a i j = crossE τ s a i j
def claim_56 : Prop :=
  ∀ (n : ℕ) (a : Col n) (τ s : ℝ), 2 ≤ n → 0 < τ → 0 < s →
    ∀ i : Fin n, entryE τ s a i i = diagE τ a i

theorem refute_claim_55 : ¬ claim_55 := by
  intro h
  have u := h 2 (fun _ => 1) 1 1 le_rfl one_pos one_pos 0 1 (by decide)
  unfold entryE at u
  simp_rw [(printedDerivative _ _ _ _ _).deriv] at u
  have e : (fun t => -omitProd (axis (fun _ : Fin 2 => 1) 1 t) 0 /(2*1)) =
      fun t : ℝ => -t/(2*1) := by
    funext t
    norm_num [omitProd,axis,show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide]
  have hd : HasDerivAt (fun t : ℝ => -t/(2*1)) (-1/(2*1)) 1 :=
    (hasDerivAt_id' (1:ℝ)).neg.div_const (2*1)
  rw [e,hd.deriv] at u
  norm_num [crossE,omitProd,Fin.prod_univ_two] at u

theorem refute_claim_56 : ¬ claim_56 := by
  intro h
  have u := h 2 (fun _ => 1) 1 1 le_rfl one_pos one_pos 0
  unfold entryE at u
  simp_rw [(printedDerivative _ _ _ _ _).deriv] at u
  simp [diagE,omitProd,axis,show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide] at u

def claim_57 : Prop :=
  ∀ (n : ℕ) (a τ s : ℝ), 2 ≤ n → 0 < τ → 0 < s →
    printE τ s (fun _ : Fin n => a) = (s-a^n)/(2*τ)
theorem prove_claim_57 : claim_57 := by
  intro n a τ s _ _ _
  simp [printE]

noncomputable def gradS (n : ℕ) (s τ a : ℝ) := -(s-a^n)*a^(n-1)/τ
noncomputable def offS (n : ℕ) (s τ a : ℝ) := 2/τ*a^(2*n-2) - s/τ*a^(n-2)
noncomputable def onS (n : ℕ) (τ a : ℝ) := 1/τ*a^(2*n-2)
noncomputable def eigS (n : ℕ) (s τ a : ℝ) := (2*(n:ℝ)-1)/τ*a^(2*n-2) - ((n:ℝ)-1)/τ*s*a^(n-2)
noncomputable def blockS (n : ℕ) (s τ a : ℝ) : Design n n :=
  Matrix.of fun i j => if i=j then onS n τ a else offS n s τ a
def claim_58 : Prop :=
  ∀ (n : ℕ) (s τ a : ℝ), 2 ≤ n → 0 < τ → 0 < s →
    let z := fun _ : Fin n => a
    (∀ i, -force τ s z i = gradS n s τ a) ∧
    (∀ i j, i ≠ j → crossE τ s z i j = offS n s τ a) ∧
    ∀ i, diagE τ z i = onS n τ a

theorem constOmit (n : ℕ) (a : ℝ) (i : Fin n) : omitProd (fun _ => a) i = a^(n-1) := by
  simp [omitProd, Finset.card_erase_of_mem]
theorem prove_claim_58 : claim_58 := by
  intro n s τ a hn ht hs z
  refine ⟨?_,?_,?_⟩
  · intro i
    simp [z,force,constOmit,gradS]; ring
  · intro i j hij
    have k : omitBoth z i j = a^(n-2) := by
      have mem : j ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩
      simp [omitBoth,z,Finset.card_erase_of_mem mem,Finset.card_erase_of_mem, Nat.sub_sub]
    rw [crossE,k]
    have a1 : a^(2*n-2) = a^(n-1)*a^(n-1) := by rw [← pow_add,show n-1+(n-1)=2*n-2 by omega]
    have a2 : a^n*a^(n-2) = a^(n-1)*a^(n-1) := by rw [← pow_add,← pow_add,show n+(n-2)=n-1+(n-1) by omega]
    simp only [z,constOmit,Finset.prod_const,Finset.card_univ,Fintype.card_fin,offS,a1]
    field_simp
    linarith
  · intro i
    rw [diagE,onS,show 2*n-2 = (n-1)*2 by omega,pow_mul]
    simp [z,constOmit,div_eq_mul_inv,mul_comm]

def claim_59 : Prop :=
  ∀ (n : ℕ) (s τ a : ℝ), 2 ≤ n → 0 < τ → 0 < s →
    let z := fun _ : Fin n => a
    (Matrix.of fun i j => if i = j then diagE τ z i else crossE τ s z i j) = blockS n s τ a
theorem prove_claim_59 : claim_59 := by
  intro n s τ a hn ht hs z
  obtain ⟨_,h,g⟩ := prove_claim_58 n s τ a hn ht hs
  ext i j
  simp only [Matrix.of_apply,blockS]
  split
  · exact g i
  · exact h i j (by assumption)

def claim_60 : Prop :=
  ∀ (n : ℕ) (s τ a : ℝ), 2 ≤ n → 0 < τ → 0 < s →
    blockS n s τ a *ᵥ (fun _ => 1) = eigS n s τ a • (fun _ : Fin n => (1:ℝ)) ∧
    eigS n s τ a = onS n τ a + ((n:ℝ)-1)*offS n s τ a
theorem prove_claim_60 : claim_60 := by
  intro n s τ a hn ht hs
  have e : eigS n s τ a = onS n τ a + ((n:ℝ)-1)*offS n s τ a := by
    unfold eigS onS offS
    ring
  refine ⟨?_,e⟩
  funext i
  simp only [blockS,mulVec,dotProduct,Matrix.of_apply,mul_one,Pi.smul_apply,smul_eq_mul,e]
  have z (j : Fin n) : (if i=j then onS n τ a else offS n s τ a) =
      offS n s τ a + if i=j then onS n τ a - offS n s τ a else 0 := by split <;> ring
  simp_rw [z]
  rw [Finset.sum_add_distrib]
  simp
  <;> ring

def claim_61 : Prop :=
  ∀ (n : ℕ) (s τ a : ℝ), 2 ≤ n → 0 < τ → 0 < s → IsUnit (blockS n s τ a).det →
  let one := fun _ : Fin n => (1:ℝ)
  let w := (blockS n s τ a)⁻¹
  let f := gradS n s τ a
  eigS n s τ a ≠ 0 ∧
  a • one - w *ᵥ (f • one) = a • one - f • (w *ᵥ one) ∧
  a • one - f • (w *ᵥ one) = (a - f / eigS n s τ a) • one
theorem prove_claim_61 : claim_61 := by
  intro n s τ a hn ht hs h one w f
  have he : eigS n s τ a • (w *ᵥ one) = one := by
    rw [← mulVec_smul,← (prove_claim_60 n s τ a hn ht hs).1,mulVec_mulVec]
    unfold w
    rw [Matrix.nonsing_inv_mul _ h,one_mulVec]
  have hv : eigS n s τ a ≠ 0 := by
    intro z
    rw [z,zero_smul] at he
    exact zero_ne_one (congrFun he ⟨0,by omega⟩)
  refine ⟨hv, by rw [mulVec_smul],?_⟩
  rw [sub_smul,div_eq_mul_inv,mul_smul,show (eigS n s τ a)⁻¹ • one = w *ᵥ one by
    conv_lhs => rhs; rw [← he]
    rw [inv_smul_smul₀ hv]]

noncomputable def newtonS (n : ℕ) (s τ a : ℝ) := a - gradS n s τ a/eigS n s τ a
def claim_62 : Prop :=
  ∀ (n : ℕ) (s τ : ℝ), 2 ≤ n → 0 < τ → 0 < s →
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, 0 < a → a < ε →
      eigS n s τ a ≤ 0 ∧ ((∀ k : ℕ, IsUnit (blockS n s τ ((newtonS n s τ)^[k] a)).det) →
        ¬ Tendsto (fun k : ℕ => (newtonS n s τ)^[k] a)
        atTop (𝓝 (s ^ ((n:ℝ)⁻¹))))

noncomputable def exponent (n : ℕ) := (2:ℝ) - 2/n
def claim_26 : Prop :=
  ∀ (n : ℕ) (τ s a : ℝ) (u : ℝ → ℝ) (t : ℝ),
    2 ≤ n → 0 < τ → 0 ≤ a → u t = a →
    HasDerivAt u ((s-a^n)*a^(n-1)/τ) t →
    HasDerivAt (fun z => (u z)^n) ((n:ℝ)*(a^n)^exponent n*(s-a^n)/τ) t
theorem prove_claim_26 : claim_26 := by
  intro n τ s a u t hn ht ha he hd
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hz : (n:ℝ) ≠ 0 := by linarith
  have pow : (a^n)^exponent n = a^(n-1) * a^(n-1) := by
    rw [← Real.rpow_natCast_mul ha, ← pow_add,
      show (n:ℝ)*exponent n = ((↑(n-1+(n-1) : ℕ)):ℝ) by
        rw [Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
        unfold exponent
        field_simp
        <;> ring,Real.rpow_natCast]
  convert hd.pow n using 1
  rw [pow,he]
  ring

def claim_27 : Prop :=
  ∀ s u : ℝ, 0 < u →
    Tendsto (fun n : ℕ => (n:ℝ)*u^exponent n*(s-u)/(n+1:ℝ)) atTop (𝓝 (u^2*(s-u)))
theorem prove_claim_27 : claim_27 := by
  intro s u hu
  have k : Tendsto (fun n : ℕ => exponent n) atTop (𝓝 2) := by
    simpa [exponent] using (tendsto_const_nhds (x := (2:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  have hr : Tendsto (fun n : ℕ => (n:ℝ)/((n:ℝ)+1)) atTop (𝓝 1) := by
    have g : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
    have e : (fun n : ℕ => (n:ℝ)/((n:ℝ)+1)) = fun n : ℕ => 1-((n:ℝ)+1)⁻¹ := by
      funext n
      have hn : 0 < (n:ℝ)+1 := by positivity
      field_simp
      <;> ring
    rw [e]
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_zero.comp g)
  have g := (hr.mul ((tendsto_const_nhds (x:=u)).rpow k (Or.inl hu.ne'))).mul_const (s-u)
  simp only [one_mul,Real.rpow_two] at g
  refine g.congr' (Eventually.of_forall fun n => ?_)
  ring

noncomputable def factor17 (s x y : ℝ) :=
  Real.log (y*(x-s)/(x*(y-s)))/s^2 + 1/(s*x)-1/(s*y)
noncomputable def time17 (τ s x y : ℝ) (N : ℕ) := τ/N * factor17 s x y

def claim_28 : Prop :=
  ∀ (τ s x y : ℝ) (N : ℕ), 3 ≤ N → 0 < τ → 0 < x → x < y → y < s →
    τ/N * (∫ u in x..y, (1:ℝ)/(u^2*(s-u))) = time17 τ s x y N

def claim_29 : Prop :=
  ∀ τ s x y : ℝ, 0 < τ → 0 < x → x < y → y < s →
    Tendsto (time17 τ s x y) atTop (𝓝 0)
theorem prove_claim_29 : claim_29 := by
  intro τ s x y _ _ _ _
  change Tendsto (fun n : ℕ => τ/n * factor17 s x y) atTop (𝓝 0)
  simpa using (tendsto_const_div_atTop_nhds_zero_nat τ).mul_const (factor17 s x y)

noncomputable def tSmall (c s x y : ℝ) := c * Real.log (y*(s-x)/(x*(s-y)))
noncomputable def tBig (c s x y : ℝ) := c*(Real.log (y*(x-s)/(x*(y-s)))+s/x-s/y)
def claim_65 : Prop :=
  ∀ c s x y : ℝ, 0 < c → 0 < x → x < y → y < s →
    tSmall c s x y = times (2*c*s) s x y ∧
    Tendsto (fun n : ℕ => time17 (c*n*s^exponent n) s x y (n+1)) atTop (𝓝 (tBig c s x y))
theorem prove_claim_65 : claim_65 := by
  intro c s x y hc hx hxy hy
  have hs := (hx.trans hxy).trans hy
  constructor
  · unfold tSmall times
    field_simp
  have hh := prove_claim_27 (s+1) s hs
  have h' : Tendsto (fun n : ℕ => (n:ℝ)*s^exponent n/((n:ℝ)+1)) atTop (𝓝 (s^2)) := by
    simpa using hh
  have ht : tBig c s x y = c*s^2*factor17 s x y := by
    have hy0 := hx.trans hxy
    unfold tBig factor17
    field_simp
    <;> ring
  rw [ht]
  refine ((h'.const_mul c).mul_const (factor17 s x y)).congr' (Eventually.of_forall fun n => ?_)
  simp only [time17,Nat.cast_add,Nat.cast_one]
  ring

def claim_66 : Prop :=
  ∀ c s : ℝ, 0 < c → 0 < s →
  (∀ x y, 0 < x → x < y → y < s →
    tBig c s x y - tSmall c s x y = c*s/x - c*s/y) ∧
    Tendsto (fun e => (tBig c s e (s-e)-tSmall c s e (s-e))/(c*s/e)) (𝓝[>] 0) (𝓝 1)
theorem prove_claim_66 : claim_66 := by
  intro c s hc hs
  have e (x y : ℝ) : tBig c s x y - tSmall c s x y = c*s/x - c*s/y := by
    unfold tBig tSmall
    rw [show y*(x-s)/(x*(y-s)) = y*(s-x)/(x*(s-y)) by
      rw [show x-s = -(s-x) by ring,show y-s = -(s-y) by ring,mul_neg,mul_neg,neg_div_neg_eq]]
    ring
  refine ⟨fun x y _ _ _ => e x y,?_⟩
  have z : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have l : Tendsto (fun u : ℝ => 1-u/(s-u)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Pi.div_def,Pi.sub_def] using (tendsto_const_nhds (x:=(1:ℝ))).sub
      (z.div ((tendsto_const_nhds (x:=s)).sub z) (by simpa using hs.ne'))
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin, z.eventually (gt_mem_nhds hs)] with u hu h
  have hu' := Set.mem_Ioi.mp hu
  have hk : 0 < s-u := sub_pos.mpr h
  rw [e]
  field_simp
  <;> ring

theorem exponentId {n : ℕ} (hn : 2 ≤ n) : (n:ℝ) * exponent n = ((↑(2*n-2 : ℕ)):ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [Nat.cast_sub (by omega : 2 ≤ 2*n),Nat.cast_mul,Nat.cast_ofNat]
  unfold exponent
  field_simp
  <;> ring

def claim_63 : Prop :=
  ∀ (n : ℕ) (s τ : ℝ), 2 ≤ n → 0 < s → 0 < τ →
    let z := s ^ ((n:ℝ)⁻¹)
    eigS n s τ z = n/τ * s^exponent n ∧
    ∀ a : ℝ, 0 ≤ a → a ≤ z → eigS n s τ a ≤ eigS n s τ z

theorem prove_claim_63 : claim_63 := by
  intro n s τ hn hs ht z
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n:ℝ) ≠ 0 := by linarith
  have hz : z^n = s := Real.rpow_inv_natCast_pow hs.le (by omega)
  have hdz : z^(2*n-2) = s^exponent n := by
    calc
      _ = (z^n)^exponent n := by
        rw [← Real.rpow_natCast_mul (show 0 ≤ z from Real.rpow_nonneg hs.le _),exponentId hn,
          Real.rpow_natCast]
      _ = _ := by rw [hz]
  have p (a : ℝ) : a^(2*n-2) = a^n*a^(n-2) := by
    rw [← pow_add,show n+(n-2)=2*n-2 by omega]
  have zz : eigS n s τ z = n/τ*s^exponent n := by
    rw [eigS,← hdz,p,hz]
    ring
  refine ⟨zz,fun a ha h => ?_⟩
  rw [zz,← hdz]
  have hi : a^n ≤ s := by rw [← hz]; exact pow_le_pow_left₀ ha h _
  have hd : 0 ≤ (n:ℝ)-1 := by linarith
  calc
    _ ≤ n/τ * a^(2*n-2) := by
      rw [eigS,p]
      field_simp
      linarith [mul_le_mul_of_nonneg_left hi (mul_nonneg hd (pow_nonneg ha (n-2)))]
    _ ≤ _ := by gcongr

def claim_64 : Prop :=
  ∀ c s τ : ℝ, 0 < c → 0 < s → 0 < τ →
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
     |c / eigS n s τ (s ^ ((n:ℝ)⁻¹))| ≤ K / (((n:ℝ)+1)*s^2)
theorem rateLimit (s : ℝ) (hs : 0 < s) :
    Tendsto (fun n : ℕ => (n:ℝ)*s^exponent n/((n:ℝ)+1)) atTop (𝓝 (s^2)) := by
  simpa using prove_claim_27 (s+1) s hs

theorem prove_claim_64 : claim_64 := by
  intro c s τ hc hs ht
  refine ⟨2*c*τ,by positivity,?_⟩
  have hk := (rateLimit s hs).eventually (lt_mem_nhds
    (show s^2/2 < s^2 by nlinarith))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hk
  refine ⟨max N 2,fun n hn => ?_⟩
  obtain ⟨h,h2⟩ := max_le_iff.mp hn
  have he : s^2/2 < (n:ℝ)*s^exponent n / ((n:ℝ)+1) := hN n h
  have hp : (2:ℝ) ≤ n := by exact_mod_cast h2
  have hp0 : 0 < (n:ℝ) := by linarith
  rw [(prove_claim_63 n s τ h2 hs ht).1,abs_of_pos (by positivity)]
  field_simp at he ⊢
  linarith

def claim_30 : Prop :=
  ∀ c s : ℝ, 0 < c → 0 < s →
    (∀ x y, 0 < x → x < y → y < s →
      Tendsto (fun n : ℕ => time17 (c*n*s^exponent n) s x y (n+1)) atTop (𝓝 (tBig c s x y))) ∧
    ∃ K e₀ : ℝ, 0 < K ∧ 0 < e₀ ∧ ∀ e, 0 < e → e < e₀ →
      |tBig c s e (s-e)-tSmall c s e (s-e)| ≤ K*(s/e)

theorem prove_claim_30 : claim_30 := by
  intro c s hc hs
  refine ⟨fun x y hx hy h => (prove_claim_65 c s x y hc hx hy h).2,
    c,s/2,hc,by positivity,fun e he he' => ?_⟩
  have hd : e < s-e := by linarith
  have h := (prove_claim_66 c s hc hs).1 e (s-e) he hd (by linarith)
  have hp := he.trans hd
  rw [h,abs_of_nonneg (sub_nonneg.mpr
    (div_le_div_of_nonneg_left (mul_pos hc hs).le he hd.le)),← mul_div_assoc]
  exact sub_le_self _ (by positivity)

def claim_67 : Prop :=
  let d : List ℕ := [3,5,8,10,14,20,28,36,44,54,64,74,84,94,100]
  d.length = 15 ∧ d.Nodup ∧ 3 ∈ d ∧ 100 ∈ d ∧ ∀ n ∈ d, 3 ≤ n ∧ n ≤ 100
theorem prove_claim_67 : claim_67 := by
  unfold claim_67
  dsimp
  refine ⟨rfl,by decide,by decide,by decide,?_⟩
  simp
  <;> omega

def claim_79 : Prop :=
  ∀ k ∈ ([1,5,100] : List ℕ), (500:ℕ)*1000 = 5 * 10^5
theorem prove_claim_79 : claim_79 := by intro _ _; norm_num

theorem prove_claim_18 : claim_18 := by
  intro τ s ht hs
  constructor
  · intro a b
    constructor
    · rintro ⟨u,v⟩
      by_cases h : a*b = s
      · exact Or.inl h
      have e := sub_ne_zero.mpr (Ne.symm h)
      exact Or.inr ⟨(mul_eq_zero.mp (by linarith : a*(s-a*b)=0)).resolve_right e,
        (mul_eq_zero.mp (by linarith : b*(s-a*b)=0)).resolve_right e⟩
    · rintro (h|⟨rfl,rfl⟩)
      · simp [flow2,h]
      · simp [flow2]
  refine ⟨√s,Real.sqrt_pos.mpr hs,fun r hr => ?_⟩
  let x := min (s/2) (r^2/4)
  have hp : 0 < x := lt_min (by positivity) (by positivity)
  have hx : x < s := (min_le_left _ _).trans_lt (by linarith)
  let u := learnt τ s x
  obtain ⟨h0,hb,_,hl⟩ := prove_claim_22 τ s x ht hp hx
  refine ⟨fun t => √(u t),fun t => √(u t),?_,?_,?_⟩
  · intro t h
    obtain ⟨hz,_,hD⟩ := hb t h
    have hd : HasDerivAt (fun x => √(u x)) ((2*u t*(s-u t)/τ)/(2*√(u t))) t := hD.sqrt hz.ne'
    refine ⟨_,_,hd,hd,?_⟩
    have pos : 0 < u t := hz
    have eq := Real.sq_sqrt pos.le
    unfold flow2
    rw [and_self,Real.mul_self_sqrt pos.le]
    have hp' := Real.sqrt_pos.mpr pos
    field_simp
    <;> linarith [congrArg (fun k => k*(s-u t)) eq]
  · simp only [u,h0,Real.sq_sqrt hp.le]
    have h : x ≤ r^2/4 := min_le_right _ _
    linarith [sq_pos_of_pos hr]
  obtain ⟨t,hu,hw⟩ := ((hl.eventually (lt_mem_nhds (show s/2<s by linarith))).and
    (eventually_ge_atTop (0:ℝ))).exists
  refine ⟨t,hw,?_⟩
  rw [Real.sq_sqrt hs.le, Real.sq_sqrt (show 0 ≤ u t from (hb t hw).1.le)]
  linarith [show s/2 < u t from hu]

noncomputable def ort (U : Design n n) := Uᵀ * U = 1 ∧ U * Uᵀ = 1
noncomputable def ips (X Y : Design n m) := ∑ i, ∑ j, X i j * Y i j
noncomputable def errSq (X Y : Design n m) := ips (X-Y) (X-Y)
noncomputable def dataLoss (X : Design n p) (Y : Design m p) (A : Design h n) (B : Design m h) :=
  errSq Y (B*A*X)
noncomputable def residue (X : Design n p) (Y : Design m p) (W : Design m n) :=
  Y*Xᵀ - W*(X*Xᵀ)

def claim_1 : Prop :=
  ∀ (n m : ℕ) (F : Col n →ₗ[ℝ] Col m), ∃ W : Design m n, ∀ x, F x = W *ᵥ x
theorem prove_claim_1 : claim_1 := by
  intro n m F
  exact ⟨LinearMap.toMatrix' F, fun x => (LinearMap.toMatrix'_mulVec F x).symm⟩

def claim_2 : Prop :=
  ∀ (n m h p : ℕ) (X : Design n p) (Y : Design m p), 0 < h → 0 < m → X ≠ 0 →
    ¬ ConvexOn ℝ Set.univ (fun W : Design h n × Design m h => dataLoss X Y W.1 W.2)

theorem leftAdj (R : Design m p) (B : Design m h) (D : Design h p) :
    ips R (B*D) = ips (Bᵀ*R) D := by
  simp only [ips,Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum,Finset.sum_mul]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_congr rfl fun i _ => by ring
theorem turnAdj (R S : Design m p) : ips R S = ips Rᵀ Sᵀ := by
  simp only [ips,Matrix.transpose_apply]
  rw [Finset.sum_comm]
theorem rightAdj (R : Design m p) (D : Design m h) (X : Design h p) :
    ips R (D*X) = ips (R*Xᵀ) D := by
  rw [turnAdj, Matrix.transpose_mul,leftAdj, turnAdj (R*Xᵀ) D,
    Matrix.transpose_mul,Matrix.transpose_transpose]
theorem residEq (X : Design n p) (Y : Design m p) (W : Design m n) :
    (Y-W*X)*Xᵀ = residue X Y W := by rw [Matrix.sub_mul,Matrix.mul_assoc W,residue]

theorem diffLoss (Y X Z : Design m p) :
    HasDerivAt (fun t : ℝ => errSq Y (X + t • Z)) (-2 * ips (Y-X) Z) 0 := by
  simp only [errSq,ips,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum fun j _ => ?_)
  have a := (((hasDerivAt_id' (0:ℝ)).mul_const (Z i j)).const_add (X i j)).const_sub (Y i j)
  convert a.mul a using 1
  <;> ring

def claim_23 : Prop :=
  ∀ (n m h k p : ℕ) (X : Design n p) (Y : Design m p) (L : Design m h)
    (W : Design h k) (C : Design k n) (D : Design h k),
  HasDerivAt (fun t : ℝ => errSq Y (L*(W+t • D)*C*X))
    (-2 * ips (Lᵀ * residue X Y (L*W*C) * Cᵀ) D) 0

theorem prove_claim_23 : claim_23 := by
  intro n m h k p X Y L W C D
  have hh := diffLoss Y (L*W*C*X) (L*D*C*X)
  rw [rightAdj,residEq,rightAdj,leftAdj,← Matrix.mul_assoc] at hh
  simpa only [Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul] using hh

def claim_3 : Prop :=
  ∀ (n m h p : ℕ) (X : Design n p) (Y : Design m p) (A : Design h n) (B : Design m h)
    (D : Design h n) (F : Design m h) (r : ℝ), 0 < r →
  let J := residue X Y (B*A)
  let da := r • (Bᵀ*J)
  let db := r • (J*Aᵀ)
  HasDerivAt (fun t : ℝ => dataLoss X Y (A + t • D) B) (-2/r * ips da D) 0 ∧
  HasDerivAt (fun t : ℝ => dataLoss X Y A (B + t • F)) (-2/r * ips db F) 0

theorem ips_smul (r : ℝ) (A B : Design h n) : ips (r • A) B = r * ips A B := by
  simp only [ips,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
theorem prove_claim_3 : claim_3 := by
  intro n m h p X Y A B D F r hr J da db
  dsimp only [da,db,J]
  rw [ips_smul,ips_smul,← mul_assoc,← mul_assoc (-2/r),div_mul_cancel₀ _ hr.ne']
  constructor
  · simpa [dataLoss] using prove_claim_23 n m h n p X Y B A 1 D
  · simpa [dataLoss] using prove_claim_23 n m m h p X Y 1 B A F

def claim_4 : Prop :=
  ∀ (n m h p : ℕ) (X : Design n p) (Y : Design m p) (A : Design h n) (B : Design m h)
    (r : ℝ), 0 < r →
  let R := (Y - B*A*X)*Xᵀ
  (1/r) • (r • (Bᵀ*R)) = Bᵀ * residue X Y (B*A) ∧
  (1/r) • (r • (R*Aᵀ)) = residue X Y (B*A) * Aᵀ
theorem prove_claim_4 : claim_4 := by
  intro n m h p X Y A B r hr R
  dsimp only [R]
  rw [residEq,one_div,inv_smul_smul₀ hr.ne',inv_smul_smul₀ hr.ne']
  exact ⟨rfl,rfl⟩

noncomputable def diagRect (M : Design m n) := ∀ i j, i.val ≠ j.val → M i j = 0
noncomputable def rectangular (m : ℕ) (s : Col n) : Design m n :=
  Matrix.of fun i j => if i.val = j.val then s j else 0
def claim_5 : Prop :=
  ∀ (m n : ℕ) (U : Design m m) (V : Design n n) (s : Col n), ort U → ort V →
    (∀ j, 0 ≤ s j) → Antitone s →
    (∀ j, m ≤ j.val → s j = 0) →
    ∀ i j, (U * rectangular m s * Vᵀ) i j =
      ∑ a, s a * (∑ b : Fin m, if b.val = a.val then U i b else 0) * V j a
theorem prove_claim_5 : claim_5 := by
  intro m n U V s _ _ _ _ _ i j
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by
    simp only [rectangular, Matrix.of_apply]; split <;> ring

noncomputable def rotField (U : Design m m) (V D : Design n n) (Z : Design m n)
    (A : Design h n) (B : Design m h) :=
  let Y := U*Z*Vᵀ
  let X := V*D*Vᵀ
  let W := A*Vᵀ
  let T := U*B
  let R := Y-T*W*X
  Tᵀ*R*V = Bᵀ*(Z-B*A*D) ∧ Uᵀ*(R*Wᵀ) = (Z-B*A*D)*Aᵀ
theorem rotateBoth {U : Design m m} {V : Design n n} (D : Design n n)
    (Z : Design m n) (A : Design h n) (B : Design m h) (hu : ort U) (hv : ort V) :
    rotField U V D Z A B := by
  have x : ∀ k (X : Design n k), Vᵀ * (V * X) = X := by
    intro k X; rw [← Matrix.mul_assoc,hv.1,Matrix.one_mul]
  have y : ∀ k (X : Design m k), Uᵀ * (U * X) = X := by
    intro k X; rw [← Matrix.mul_assoc,hu.1,Matrix.one_mul]
  unfold rotField
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_assoc,x,y,hv.1,hu.1,Matrix.mul_one,Matrix.one_mul,and_self]

def claim_6 : Prop :=
  ∀ (n m h : ℕ) (U : Design m m) (V : Design n n) (Z : Design m n)
    (A : Design h n) (B : Design m h), ort U → ort V → diagRect Z →
    rotField U V 1 Z A B
theorem prove_claim_6 : claim_6 := by
  intro n m h U V Z A B hu hv _
  exact rotateBoth _ _ _ _ hu hv

theorem diagProduct {X : Design m h} {Y : Design h n} (ha : diagRect X) (hb : diagRect Y) :
    diagRect (X*Y) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hi : i.val = k.val
  · rw [hb k j (by omega),mul_zero]
  rw [ha i k hi, zero_mul]

theorem diagT {X : Design m h} (ha : diagRect X) : diagRect Xᵀ :=
  fun i j h => ha j i (Ne.symm h)

def claim_69 : Prop :=
  ∀ (n m h : ℕ) (U : Design m m) (V D : Design n n) (Z : Design m n)
    (A : Design h n) (B : Design m h), ort U → ort V → diagRect Z → diagRect D →
    rotField U V D Z A B ∧ (diagRect A → diagRect B →
      diagRect (Bᵀ*(Z-B*A*D)) ∧ diagRect ((Z-B*A*D)*Aᵀ))
theorem prove_claim_69 : claim_69 := by
  intro n m h U V D Z A B hu hv hz hd
  refine ⟨rotateBoth _ _ _ _ hu hv,fun ha hb => ?_⟩
  have r : diagRect (Z-B*A*D) := by
    intro i j hij
    rw [Matrix.sub_apply,hz i j hij,diagProduct (diagProduct hb ha) hd i j hij,sub_zero]
  exact ⟨diagProduct (diagT hb) r,diagProduct r (diagT ha)⟩

def claim_31 : Prop :=
  ∀ (n p : ℕ) (X Y : Design n p) (Q L : Design n n), Y = X → ort Q → diagRect L →
    (∀ i, 0 ≤ L i i) → X*Xᵀ = Q*L*Qᵀ →
    Y*Xᵀ = X*Xᵀ ∧ Qᵀ*(Y*Xᵀ)*Q = L ∧ Y*Xᵀ = Q*L*Qᵀ
theorem prove_claim_31 : claim_31 := by
  intro n p X Y Q L e h _ _ ht
  subst Y
  refine ⟨rfl,?_,ht⟩
  rw [ht,← Matrix.mul_assoc,← Matrix.mul_assoc,h.1,one_mul,Matrix.mul_assoc,h.1,mul_one]

def claim_33 : Prop :=
  ∀ (n : ℕ) (Q F C : Design n n), ort Q → diagRect F → IsUnit C.det →
    (Q*F*C⁻¹)*(C*F*Qᵀ) = Q*(F*F)*Qᵀ
theorem prove_claim_33 : claim_33 := by
  intro n Q F C _ _ h
  have a : C⁻¹*(C*(F*Qᵀ)) = F*Qᵀ := by rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ h,one_mul]
  simp only [Matrix.mul_assoc,a]

def claim_34 : Prop :=
  ∀ (n : ℕ) (Q V R F : Design n n), ort Q → ort V → ort R → diagRect F →
    ((∃ D : Design n n, diagRect D ∧ R*F*Qᵀ = R*D*Vᵀ) → Q = V) ∧
    (Q = V → R*F*Qᵀ = R*F*Vᵀ)
theorem refute_claim_34 : ¬ claim_34 := by
  intro h
  have h1 : ort (1 : Design 1 1) := by simp [ort]
  have h2 : ort (-1 : Design 1 1) := by simp [ort]
  have d (A : Design 1 1) : diagRect A := by
    intro i j e
    exact (e (congrArg Fin.val (Subsingleton.elim i j))).elim
  have z := (h 1 1 (-1) 1 1 h1 h2 h1 (d _)).1 ⟨-1,d _,by simp⟩
  have zz := congrArg (fun A : Design 1 1 => A 0 0) z
  norm_num at zz

def exactOrientation : Prop :=
  ∀ (n : ℕ) (Q V D : Design n n), ort Q → ort V → diagRect D →
    (∀ i, 0 < D i i) → Q = V → diagRect (V*(Q*D*Qᵀ)*Vᵀ)
theorem orientationWarning : ¬ exactOrientation := by
  intro h
  let Q : Design 2 2 := !![3/5,-4/5;4/5,3/5]
  let D : Design 2 2 := !![2,0;0,1]
  have o : ort Q := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Q,Matrix.mul_apply,Fin.sum_univ_two]
  have d : diagRect D := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [D]
  have e := h 2 Q Q D o o d (by intro i; fin_cases i <;> norm_num [D]) rfl
    0 1 (by decide)
  have rt : Qᵀ = !![(3:ℝ)/5,4/5;-4/5,3/5] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q]
  rw [rt] at e
  norm_num [Q,D,Matrix.mul_apply,Fin.sum_univ_two] at e

noncomputable def leftF (Z : Design m n) (A : Design h n) (B : Design m h) := Bᵀ * (Z-B*A)
noncomputable def rightF (Z : Design m n) (A : Design h n) (B : Design m h) := (Z-B*A) * Aᵀ
noncomputable def atRest (Z : Design m n) (A : Design h n) (B : Design m h) :=
  leftF Z A B = 0 ∧ rightF Z A B = 0
noncomputable def modeData (s : Col n) := (∀ i, 0 ≤ s i) ∧ Antitone s
def claim_7 : Prop :=
  ∀ (n h : ℕ) (s : Col n) (A : Design h n) (B : Design n h) (i : Fin n) (j : Fin h),
  leftF (Matrix.diagonal s) A B j i =
    (s i-(B*A) i i)*B i j - ∑ k ∈ Finset.univ.erase i, B k j*(B*A) k i ∧
  rightF (Matrix.diagonal s) A B i j =
    (s i-(B*A) i i)*A j i - ∑ k ∈ Finset.univ.erase i, A j k*(B*A) i k
theorem prove_claim_7 : claim_7 := by
  intro n h s A B i j
  constructor
  · rw [leftF,Matrix.mul_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Matrix.transpose_apply,Matrix.sub_apply,Matrix.diagonal_apply_eq,mul_comm (B i j),sub_eq_add_neg _ (∑ _ ∈ _, _),
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Matrix.transpose_apply,Matrix.sub_apply,Matrix.diagonal_apply_ne s (Finset.mem_erase.mp hk).1]
    ring
  · rw [rightF,Matrix.mul_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      Matrix.transpose_apply,Matrix.sub_apply,Matrix.diagonal_apply_eq,sub_eq_add_neg _ (∑ _ ∈ _, _),
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Matrix.transpose_apply,Matrix.sub_apply,
      Matrix.diagonal_apply_ne s (Ne.symm (Finset.mem_erase.mp hk).1)]
    ring

def claim_8 : Prop :=
  ∀ (n m h : ℕ) (Z : Design m n) (A : Design h n) (B : Design m h)
    (D : Design h n) (F : Design m h) (τ : ℝ), diagRect Z → 0 < τ →
  HasDerivAt (fun t : ℝ => errSq Z (B*(A+t • D))/(2*τ)) (-ips (leftF Z A B) D/τ) 0 ∧
  HasDerivAt (fun t : ℝ => errSq Z ((B+t • F)*A)/(2*τ)) (-ips (rightF Z A B) F/τ) 0
theorem prove_claim_8 : claim_8 := by
  intro n m h Z A B D F τ _ ht
  obtain ⟨u,v⟩ := prove_claim_3 n m h n 1 Z A B D F 1 one_pos
  simp only [dataLoss,residue,Matrix.transpose_one,Matrix.mul_one,one_smul,div_one] at u v
  unfold leftF rightF
  constructor
  · convert u.div_const (2*τ) using 1 <;> ring
  · convert v.div_const (2*τ) using 1 <;> ring

def claim_9 : Prop :=
  ∀ (n h : ℕ) (s : Col n) (A : Design h n) (B : Design n h), 0 < h → modeData s →
    atRest (Matrix.diagonal s) A B → ∀ i j, (B*A) j i = if i=j then s i else 0

def claim_10 : Prop :=
  ∀ (n h : ℕ) (s : Col n) (A : Design h n) (B : Design n h), 0 < h → modeData s →
    atRest (Matrix.diagonal s) A B → ∀ i, s i = 0 → ∀ j, A j i = 0 ∧ B i j = 0

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  let s : Col 2 := ![2,1]
  let A : Design 1 2 := !![2,0]
  let B : Design 2 1 := !![1;0]
  have hs : modeData s := by
    constructor
    · intro i; fin_cases i <;> norm_num [s]
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [s]
  have he : atRest (Matrix.diagonal s) A B := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [s,A,B,leftF,rightF,Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply]
  have e := h 2 1 s A B one_pos hs he 1 1
  norm_num [A,B,s,Matrix.mul_apply] at e
theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  let A : Design 1 1 := 1
  have he : atRest (Matrix.diagonal (fun _ : Fin 1 => (0:ℝ))) A 0 := by
    simp [atRest,leftF,rightF]
  have e := (h 1 1 (fun _ => 0) A 0 one_pos
    ⟨fun _ => le_rfl,fun _ _ _ => le_rfl⟩ he 0 rfl 0).1
  norm_num [A] at e

noncomputable def active (A : Design h n) (B : Design n h) (i : Fin n) :=
  (∃ j, A j i ≠ 0) ∨ (∃ j, B i j ≠ 0)
noncomputable def sheet (s : Col n) (h : ℕ) (I : Finset (Fin n)) :=
  ∃ (A : Design h n) (B : Design n h), atRest (Matrix.diagonal s) A B ∧
    (∀ i, active A B i ↔ i ∈ I) ∧ B*A = Matrix.diagonal (fun i => if i ∈ I then s i else 0)

def claim_11 : Prop :=
  ∀ (n h : ℕ) (s : Col n), 0 < h → h < n → modeData s →
  let r := (Finset.univ.filter fun i => 0 < s i).card
  h ≤ r →
  ((∀ (A : Design h n) (B : Design n h), atRest (Matrix.diagonal s) A B →
    (∀ i j, i ≠ j → (B*A) i j = 0) →
    (∀ i, active A B i → (B*A) i i = s i ∧ 0 < s i) →
    ∃ I : Finset (Fin n), I.card ≤ h ∧ ∀ i, active A B i → i ∈ I) ∧
    ∃ G : Finset (Finset (Fin n)), G.card = Nat.choose r h ∧
      ∀ I, I ∈ G ↔ I.card = h ∧ (∀ i ∈ I, 0 < s i) ∧ sheet s h I)

noncomputable def lossPair (Z : Design m n) (W : Design h n × Design m h) := errSq Z (W.2*W.1)
def claim_12 : Prop :=
  ∀ (n m h : ℕ) (Z : Design m n) (A : Design h n) (B : Design m h),
    0 < h → h < n → h < m → diagRect Z → atRest Z A B →
    IsMinOn (lossPair (h:=h) Z) Set.univ (A,B) ∨
    ∀ r : ℝ, 0 < r →
      (∃ W : Design h n × Design m h, errSq W.1 A + errSq W.2 B < r^2 ∧ lossPair Z W < lossPair Z (A,B)) ∧
      (∃ W : Design h n × Design m h, errSq W.1 A + errSq W.2 B < r^2 ∧ lossPair Z (A,B) < lossPair Z W)

def claim_13 : Prop :=
  ∀ (n m h : ℕ) (U : Design m m) (V : Design n n) (s : Col n)
    (A : Design h n) (B : Design m h), 0 < h → h < n → h < m → ort U → ort V →
    modeData s → (∀ i, m ≤ i.val → s i = 0) →
    (∀ i j : Fin n, i.val < h → h ≤ j.val → s j < s i) →
    let Z := U*rectangular m s*Vᵀ
    IsLocalMin (lossPair (h:=h) Z) (A,B) →
    B*A = U*rectangular m (fun i : Fin n => if i.val < h then s i else 0)*Vᵀ ∧
    ∀ (C : Design h n) (D : Design m h), errSq Z (B*A) ≤ errSq Z (D*C)

def claim_14 : Prop :=
  ∀ (n h : ℕ) (A : Design h n) (B : Design n h) (R : Design h h) (s : Col n),
    ort R → diagRect A → diagRect B →
    let F := Rᵀ * leftF (Matrix.diagonal s) (R*A) (B*Rᵀ)
    let G := rightF (Matrix.diagonal s) (R*A) (B*Rᵀ) * R
    diagRect F ∧ diagRect G ∧ ∀ (i : Fin n) (k : Fin h), i.val = k.val →
      F k i = B i k * (s i - A k i * B i k) ∧ G i k = A k i * (s i - A k i * B i k)

def claim_68 : Prop :=
  ∀ (n m h p : ℕ) (X : Design n p) (Y : Design m p) (A : Design h n) (B : Design m h)
   (U : Design m m) (V D : Design n n) (s : Col n), 0 < h → h < m → h < n →
    ort U → ort V → modeData s → diagRect D → (∀ i, 0 < D i i) →
    X*Xᵀ = V*D*Vᵀ → Y*Xᵀ = U*rectangular m s*Vᵀ →
    (∀ (C : Design h n) (F : Design m h), dataLoss X Y A B ≤ dataLoss X Y C F) →
    let Z := Y*Xᵀ*(X*Xᵀ)⁻¹
    ∀ (C : Design h n) (F : Design m h), errSq Z (B*A) ≤ errSq Z (F*C)

theorem twoDist (A B : Design 2 2) : errSq A B =
    (A 0 0 - B 0 0)^2 + (A 0 1 - B 0 1)^2 +
    (A 1 0 - B 1 0)^2 + (A 1 1 - B 1 1)^2 := by
  simp [errSq,ips,Fin.sum_univ_two]
  ring
theorem refute_claim_68 : ¬ claim_68 := by
  intro h
  let X : Design 2 2 := !![2,0;0,1]
  let Y : Design 2 2 := !![3,0;0,2]
  let D : Design 2 2 := !![4,0;0,1]
  let V : Design 2 2 := !![1/4,0;0,1]
  let s : Col 2 := ![6,2]
  let A : Design 1 2 := !![3/2,0]
  let B : Design 2 1 := !![1;0]
  have best : ∀ (C : Design 1 2) (F : Design 2 1), dataLoss X Y A B ≤ dataLoss X Y C F := by
    intro C F
    rw [dataLoss,dataLoss,twoDist,twoDist]
    norm_num [A,B,X,Y,Matrix.mul_apply,Fin.sum_univ_two]
    linarith [sq_nonneg (2*F 0 0*C 0 0 + 2/3*F 1 0*C 0 1 - 3),
      sq_nonneg (F 0 0*C 0 1 - 4/3*F 1 0*C 0 0),sq_nonneg (F 1 0*C 0 0),
      sq_nonneg (F 1 0*C 0 1)]
  have xx : X*Xᵀ = D := by
    ext i j;fin_cases i <;> fin_cases j <;> norm_num [D,X,Matrix.mul_apply,Fin.sum_univ_two]
  have ux : Y*Xᵀ = rectangular 2 s := by
    ext i j;fin_cases i <;> fin_cases j <;>
      norm_num [Y,X,s,rectangular,Matrix.mul_apply,Fin.sum_univ_two]
  have inv : D⁻¹ = V := by
    apply Matrix.inv_eq_right_inv
    ext i j;fin_cases i <;> fin_cases j <;>
      norm_num [D,V,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  have hh : ort (1 : Design 2 2) := by simp [ort]
  have hs : modeData s := by
    constructor
    · intro i;fin_cases i <;> norm_num [s]
    · intro i j;fin_cases i <;> fin_cases j <;> norm_num [s]
  have z := h 2 2 1 2 X Y A B 1 1 D s one_pos (by decide) (by decide) hh hh hs
    (by intro i j;fin_cases i <;> fin_cases j <;> norm_num [D])
    (by intro i; fin_cases i <;> norm_num [D]) (by simpa using xx) (by simpa using ux)
    best !![0,2] !![0;1]
  rw [xx,inv,ux,twoDist,twoDist] at z
  norm_num [A,B,rectangular,V,s,Matrix.mul_apply,Fin.sum_univ_two] at z

def claim_32 : Prop :=
  ∀ (n : ℕ) (τ : ℝ) (Q : Design n n) (d : Col n) (A B : ℝ → Design n n),
    0 < τ → ort Q → (∀ i, 0 < d i) →
    (∃ R : Design n n, ort R ∧ ∃ a b : Col n, (∀ i, 0 < a i ∧ 0 < b i ∧ a i*b i < 1) ∧
      A 0 = R*Matrix.diagonal a*Qᵀ ∧ B 0 = Q*Matrix.diagonal b*Rᵀ) →
    let D := Q*Matrix.diagonal d*Qᵀ
    (∀ t : ℝ, 0 ≤ t →
      ∀ i j, HasDerivAt (fun u => A u i j) (((B t)ᵀ*(D-B t*A t*D)) i j/τ) t ∧
      HasDerivAt (fun u => B u i j) (((D-B t*A t*D)*(A t)ᵀ) i j/τ) t) →
    (∀ t : ℝ, 0 ≤ t → ∃ v : Col n, B t*A t = Q*Matrix.diagonal v*Qᵀ ∧ ∀ i, v i < 1) ∧
    Tendsto (fun t => B t*A t) atTop (𝓝 (D*D⁻¹))

def claim_24 : Prop :=
  ∀ (n m k l : ℕ) (U : Design m m) (V : Design n n) (Q : Design k k) (R : Design l l)
    (L : Design m k) (C : Design l n) (W : Design k l) (s : Col n), ort U → ort V →
    ort Q → ort R → diagRect L → diagRect C → diagRect W →
    let T := U*L*Qᵀ
    let X := R*C*Vᵀ
    let Y := U*rectangular m s*Vᵀ
    let F := Qᵀ*Tᵀ*(Y-T*(Q*W*Rᵀ)*X)*Xᵀ*R
    diagRect F ∧ ∀ (i : Fin n) (j : Fin m) (a : Fin k) (b : Fin l),
      i.val = j.val → i.val = a.val → i.val = b.val →
      F a b = L j a*C b i*(s i-L j a*W a b*C b i) ∧
      ∀ τ : ℝ, 0 < τ →
        HasDerivAt (fun x => (s i-L j a*x*C b i)^2/(2*τ)) (-F a b/τ) (W a b)

def claim_52 : Prop :=
  ∀ (n : ℕ) (R : Design n n) (a b : Col n), ort R →
    (∃ i, a i ^ 2 ≠ b i ^ 2) →
    let A := R*Matrix.diagonal a
    let B := R*Matrix.diagonal b
    A*Aᵀ ≠ B*Bᵀ
theorem prove_claim_52 : claim_52 := by
  intro n R a b hr he A B h
  obtain ⟨i,hi⟩ := he
  have red (v : Col n) :
      Rᵀ * (R*Matrix.diagonal v*(R*Matrix.diagonal v)ᵀ) * R =
        Matrix.diagonal v*Matrix.diagonal v := by
    have e (X : Design n n) : Rᵀ * (R * X) = X := by rw [← mul_assoc,hr.1,one_mul]
    simp only [Matrix.transpose_mul,Matrix.diagonal_transpose,mul_assoc,e,hr.1,mul_one]
  have e := congrArg (fun X => Rᵀ * X * R) h
  dsimp only [A,B] at e
  rw [red,red] at e
  apply hi
  have d := congrArg (fun X : Design n n => X i i) e
  simpa [Matrix.diagonal_mul_diagonal,sq] using d

noncomputable def mag (x : Col n) := ∑ i, (x i)^2
theorem magDot (x : Col n) : mag x = dotProduct x x := by simp [mag, dotProduct,sq]
theorem magPositive {x : Col n} (h : x ≠ 0) : 0 < mag x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

theorem isoMag {W : Design n n} (hw : ort W) (x : Col n) :
    mag (W *ᵥ x) = mag x := by
  rw [magDot,magDot,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec,hw.1,Matrix.one_mulVec]

noncomputable def allOne (W : Design n n) :=
  ∀ t : ℝ, 0 ≤ t → ∀ x : Col n, x ≠ 0 → Wᵀ *ᵥ (W *ᵥ x) = (t^2) • x → t = 1
theorem unitSV {W : Design n n} (h : ort W) : allOne W := by
  intro t ht x hx z
  rw [Matrix.mulVec_mulVec,h.1,Matrix.one_mulVec] at z
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have u := congrFun z i
  have hs : t^2 = 1 := by
    apply mul_right_cancel₀ (show x i ≠ 0 from hi)
    rw [one_mul]
    exact u.symm
  nlinarith

def claim_38 : Prop :=
  ∀ (n : ℕ) (W : Design n n), ort W →
    allOne W ∧ ∀ (x y : Col n) (a b : ℝ), (x ≠ 0 ∨ y ≠ 0) →
      W *ᵥ x = a • x - b • y → W *ᵥ y = b • x + a • y → a^2+b^2=1
theorem prove_claim_38 : claim_38 := by
  intro n W hw
  refine ⟨unitSV hw,fun x y a b h ex ey => ?_⟩
  have h0 : 0 < mag x + mag y := by
    rcases h with h|h
    · exact add_pos_of_pos_of_nonneg (magPositive h) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _) (magPositive h)
  apply mul_right_cancel₀ h0.ne'
  rw [one_mul]
  conv_rhs => rw [← isoMag hw x,← isoMag hw y,ex,ey]
  unfold mag
  rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring

def claim_41 : Prop :=
  ∀ (n : ℕ) (L : List (Design n n)), (∀ W ∈ L, ort W) →
    ort L.prod ∧ allOne L.prod ∧ ∀ x, mag (L.prod *ᵥ x) = mag x ∧ mag (L.prodᵀ *ᵥ x) = mag x
theorem prove_claim_41 : claim_41 := by
  intro n L h
  have z : ort L.prod := by
    induction L with
    | nil => simp [ort]
    | cons W L ih =>
      have hw := h W (by simp)
      have hl := ih (fun X hx => h X (by simp [hx]))
      rw [List.prod_cons,ort,Matrix.transpose_mul]
      constructor
      · rw [mul_assoc,← mul_assoc Wᵀ,hw.1,one_mul,hl.1]
      rw [mul_assoc,← mul_assoc L.prod,hl.2,one_mul,hw.2]
  exact ⟨z,unitSV z,fun x => ⟨isoMag z x,isoMag (by rw [ort, Matrix.transpose_transpose];exact ⟨z.2,z.1⟩) x⟩⟩

noncomputable def neuron (W : Design n n) (g : ℝ) (φ : ℝ → ℝ) (x : Col n) :=
  g • (W *ᵥ (φ ∘ x))
noncomputable def pop (x : Col n) := mag x / n
def claim_70 : Prop :=
  ∀ (n : ℕ) (W : Design n n) (g : ℝ) (φ : ℝ → ℝ) (x : Col n),
    0 < n → ort W → pop (neuron W g φ x) = g^2 * ((∑ i, (φ (x i))^2)/n)
theorem prove_claim_70 : claim_70 := by
  intro n W g φ x hn hw
  rw [pop,neuron]
  have u (y : Col n) : mag (g • y) = g^2 * mag y := by
    simp [mag,mul_pow,Finset.mul_sum]
  rw [u,isoMag hw,mul_div_assoc]
  rfl

abbrev expected (n : ℕ) := Measure (Design n n)
def isotropic (E : expected n) :=
  IsProbabilityMeasure E ∧
  ∀ i j k : Fin n, Integrable (fun W => W i j * W i k) E ∧
     (∫ W, W i j * W i k ∂E) = if j=k then 1/(n:ℝ) else 0

def claim_36 : Prop :=
  ∀ (n : ℕ) (E : expected n), 0 < n → isotropic E →
    ∀ x : Col n, (∫ W, mag (W *ᵥ x) ∂E) = mag x

theorem prove_claim_36 : claim_36 := by
  intro n E hn h x
  let T (i j k : Fin n) := fun W : Design n n => (x j * x k) * (W i j * W i k)
  have good (i j k : Fin n) : Integrable (T i j k) E :=
    (h.2 i j k).1.const_mul _
  have ex (W : Design n n) : mag (W *ᵥ x) = ∑ i, ∑ j, ∑ k, T i j k W := by
    simp only [mag,mulVec,dotProduct,sq,Finset.sum_mul,Finset.mul_sum,T]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [ex]
  have good2 (i j : Fin n) : Integrable (fun W => ∑ k, T i j k W) E :=
    integrable_finsetSum  _ fun k _ => good i j k
  have good1 (i : Fin n) : Integrable (fun W => ∑ j, ∑ k, T i j k W) E :=
    integrable_finsetSum _ fun j _ => good2 i j
  have entry (i j k : Fin n) : (∫ W, T i j k W ∂E) =
      x j * x k * (if j=k then 1/(n:ℝ) else 0) := by
    rw [← (h.2 i j k).2,← integral_const_mul]
  rw [integral_finsetSum _ (fun i _ => good1 i)]
  simp_rw [integral_finsetSum _ (fun j _ => good2 _ j),
    integral_finsetSum _ (fun k _ => good _ _ k),entry]
  simp_rw [mul_ite,mul_zero,Finset.sum_ite_eq,if_pos (Finset.mem_univ _)]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul,
    show mag x = ∑ i, x i*x i from magDot x]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp

abbrev layerMean (n : ℕ) :=
  (Col n → ℝ) → (Col n → ℝ)
noncomputable def typeLayer (F : layerMean n) :=
  (∃ W : Design n n, ort W ∧ ∀ f x, F f x = f (W *ᵥ x)) ∨
  (∃ E : expected n, isotropic E ∧ ∀ f x, F f x = ∫ W, f (W *ᵥ x) ∂E)

def claim_40 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ L : List (layerMean n), (∀ F ∈ L, typeLayer F) →
    ∀ x, L.foldr (fun F f => F f) mag x = mag x
theorem prove_claim_40 : claim_40 := by
  intro n hn L hl
  induction L with
  | nil => simp
  | cons F L ih =>
    intro x
    have e := funext (ih (fun G h => hl G (by simp [h])))
    rw [List.foldr_cons,e]
    rcases hl F (by simp) with ⟨W,hw,f⟩|⟨E,he,f⟩
    · rw [f,isoMag hw]
    rw [f,prove_claim_36 n E hn he]

noncomputable def stdPdf (z : ℝ) := Real.exp (-(z^2)/2) / √(2*Real.pi)
noncomputable def inputGain (φ : ℝ → ℝ) (q z : ℝ) := (φ (√q*z))^2 * stdPdf z
noncomputable def meanStep (φ : ℝ → ℝ) (g q : ℝ) := g^2 * (∫ z, inputGain φ q z)
noncomputable def phase (φ : ℝ → ℝ) (gc : ℝ) :=
  (∀ g q, 0 < g → g < gc → 0 < q →
    Tendsto (fun l : ℕ => (meanStep φ g)^[l] q) atTop (𝓝 0)) ∧
  (∀ g, gc < g → ∃ w : ℝ, 0 < w ∧
    ∀ q, 0 < q → Tendsto (fun l : ℕ => (meanStep φ g)^[l] q) atTop (𝓝 w))
def claim_42 : Prop :=
  ∀ φ : ℝ → ℝ, (∀ x, φ x = -φ (-x)) → Continuous φ →
    (∃ a, 0 < a ∧ Tendsto φ atTop (𝓝 a) ∧ Tendsto φ atBot (𝓝 (-a))) →
    ∃ gc : ℝ, 0 < gc ∧ phase φ gc
def claim_71 : Prop :=
  ∀ (g q : ℝ) (φ : ℝ → ℝ) (x : (n : ℕ) → Col n) (W : (n : ℕ) → Design n n),
    0 ≤ q → (∀ n, ort (W n)) →
    (∀ f : ℝ → ℝ, Continuous f → (∃ C, ∀ y, |f y| ≤ C) →
      Tendsto (fun n => (∑ i, f (x n i))/(n:ℝ)) atTop (𝓝 (∫ z, f (√q*z)*stdPdf z))) →
    Continuous φ → (∃ C, ∀ y, |φ y| ≤ C) →
    Tendsto (fun n => pop (neuron (W n) g φ (x n))) atTop (𝓝 (meanStep φ g q))
theorem prove_claim_71 : claim_71 := by
  rintro g q φ x W _ hw hg hc ⟨C,hC⟩
  have hh := hg (fun t => (φ t)^2) (hc.pow 2) ⟨C^2, by
    intro y
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC y) _⟩
  refine (hh.const_mul (g^2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (prove_claim_70 n (W n) g φ (x n) hn (hw n)).symm
def claim_72 : Prop :=
  ∀ (g q : ℝ) (φ : ℝ → ℝ), 0 ≤ q → Integrable (inputGain φ q) →
   meanStep φ g q = g^2 * meanStep φ 1 q ∧
    (meanStep φ g q = q ↔ q = g^2 * ∫ z, inputGain φ q z)
theorem prove_claim_72 : claim_72 := by
  intro g q φ h _
  simp [meanStep,eq_comm]

noncomputable def attracts (f : ℝ → ℝ) (w : ℝ) := f w = w ∧
  ∃ r : ℝ, 0 < r ∧ ∀ x, 0 ≤ x → |x-w| < r →
    Tendsto (fun k : ℕ => f^[k] x) atTop (𝓝 w)
def claim_73 : Prop :=
  phase Real.tanh 1 ∧
  (∀ g : ℝ, 0 ≤ g → g < 1 →
    attracts (meanStep Real.tanh g) 0 ∧
    ∀ w : ℝ, 0 ≤ w → meanStep Real.tanh g w = w → w = 0) ∧
  (∀ g : ℝ, 1 < g →
    let f := meanStep Real.tanh g
    f 0 = 0 ∧ (∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → ∃ x : ℝ, 0 < x ∧ x < r ∧ ∃ k : ℕ, ε < |f^[k] x|) ∧
      ∃ w, 0 < w ∧ attracts f w)

noncomputable def gaussianArray (E : expected n) :=
  IsProbabilityMeasure E ∧ ∀ B : Design n n,
    E.real {W | ∀ i j, W i j ≤ B i j} =
      ∏ i, ∏ j, ∫ z in Set.Iic (√(n:ℝ) * B i j), stdPdf z

noncomputable def concentrates (E : ∀ n, expected n) (f : (n : ℕ) → Design n n → ℝ) (c : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun n => (E n).real {W | ε ≤ |f n W-c|}) atTop (𝓝 0)
def claim_37 : Prop :=
  ∀ (E : ∀ n, expected n) (v : ∀ n, Col n), (∀ n, 0 < n → gaussianArray (E n)) →
   (∀ n, 0 < n → mag (v n) = 1) →
    concentrates E (fun n W => mag (W *ᵥ v n)) 1 ∧
    concentrates E (fun n W => mag (Wᵀ *ᵥ v n)) 1

noncomputable def empSpec (W : Design n n) (f : ℂ → ℝ) :=
  (((W.map Complex.ofReal).charpoly.roots.map f).sum) / (n:ℝ)

def claim_39 : Prop :=
  ∀ (E : ∀ n, expected n), (∀ n, 0 < n → gaussianArray (E n)) →
   ∀ f : ℂ → ℝ, Continuous f → (∃ C, ∀ z, |f z| ≤ C) →
    concentrates E (fun _ W => empSpec W f)
      ((∫ x in (-1:ℝ)..1, ∫ y in (-√(1-x^2))..√(1-x^2), f (x+y*Complex.I))/Real.pi) ∧
    concentrates E (fun _ W => empSpec (Wᵀ*W) f)
      (∫ t in (0:ℝ)..4, f t * √((4-t)/t)/(2*Real.pi))

theorem prove_claim_28 : claim_28 := by
  intro τ s x y N hN hτ hx hxy hy
  have hs := (hx.trans hxy).trans hy
  have hy0 := hx.trans hxy
  have hy' := sub_pos.mpr hy
  have hx' := sub_pos.mpr (hxy.trans hy)
  let F (u : ℝ) := (Real.log u - Real.log (s-u))/s^2 - 1/(s*u)
  let f (u : ℝ) := (1:ℝ)/(u^2*(s-u))
  have d (u : ℝ) (hu : u ∈ Set.Icc x y) : HasDerivAt F (f u) u := by
    have hu1 := hx.trans_le hu.1
    have hu2 := sub_pos.mpr (lt_of_le_of_lt hu.2 hy)
    unfold F f
    convert (((Real.hasDerivAt_log hu1.ne').sub
      (((hasDerivAt_id' u).const_sub s).log hu2.ne')).div_const (s^2)).sub
      ((hasDerivAt_const u (1:ℝ)).div ((hasDerivAt_id' u).const_mul s) (mul_pos hs hu1).ne') using 1
    <;> field_simp <;> ring
  have c : ContinuousOn f (Set.Icc x y) := by
    have ha : ContinuousOn (fun u : ℝ => u^2*(s-u)) (Set.Icc x y) := by fun_prop
    apply ContinuousOn.div (continuousOn_const (c := (1:ℝ))) ha
    intro u hu
    exact (mul_pos (pow_pos (hx.trans_le hu.1) _) (sub_pos.mpr (hu.2.trans_lt hy))).ne'
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy.le
      (fun z hz => (d z hz).continuousAt.continuousWithinAt)
      (fun z hz => d z ⟨hz.1.le,hz.2.le⟩)
      (c.intervalIntegrable_of_Icc hxy.le)
  change τ/N * (∫ u in x..y, f u) = _
  rw [z]
  unfold F time17 factor17
  rw [show y*(x-s)/(x*(y-s)) = y*(s-x)/(x*(s-y)) by
    rw [← neg_sub s x,← neg_sub s y,mul_neg,mul_neg,neg_div_neg_eq],
    Real.log_div (by positivity) (by positivity), Real.log_mul hy0.ne' hx'.ne',
    Real.log_mul hx.ne' hy'.ne']
  ring

theorem diagEntry {A : Design m h} (ha : diagRect A)
    (B : Design h n) (i : Fin m) (j : Fin n) (k : Fin h) (e : i.val = k.val) :
    (A*B) i j = A i k * B k j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single k ?_ (by simp)
  intro l _ hl
  rw [ha i l (fun h => hl (Fin.ext (h.symm.trans e))),zero_mul]

theorem prove_claim_14 : claim_14 := by
  intro n h A B R s hr ha hb F G
  let X := Matrix.diagonal s - B*A
  have e : (B*Rᵀ)*(R*A) = B*A := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc B,hr.1,Matrix.mul_one]
  have u : F = Bᵀ * X := by
    unfold F leftF
    rw [e,Matrix.transpose_mul,Matrix.transpose_transpose,← Matrix.mul_assoc,← Matrix.mul_assoc,hr.1,Matrix.one_mul]
  have v : G = X * Aᵀ := by
    unfold G rightF
    rw [e,Matrix.transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,hr.1,Matrix.mul_one]
  have hx : diagRect X := by
    intro i j hij
    unfold X
    rw [Matrix.sub_apply, Matrix.diagonal_apply,if_neg (show i ≠ j from fun eq => hij (congrArg Fin.val eq)),
      diagProduct hb ha i j hij,sub_zero]
  rw [u,v]
  refine ⟨diagProduct (diagT hb) hx,diagProduct hx (diagT ha),?_⟩
  intro i k ik
  rw [diagEntry (diagT hb) X k i i ik.symm,diagEntry hx _ i k i rfl,
    Matrix.transpose_apply,Matrix.transpose_apply]
  unfold X
  rw [Matrix.sub_apply,Matrix.diagonal_apply_eq,diagEntry hb A i i k ik]
  constructor <;> ring

theorem prove_claim_2 : claim_2 := by
  intro n m h p X Y hh hm hx cv
  obtain ⟨i,j,he⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! e
    exact hx (Matrix.ext e)
  let k : Fin h := ⟨0,hh⟩
  let b : Fin m := ⟨0,hm⟩
  let U : Design h n := Matrix.of fun _ a => if a=i then 1 else 0
  let V : Design m h := Matrix.of fun _ a => if a=k then 1 else 0
  have lower (A : Design h n) (B : Design m h) : errSq Y (B*A*X) ≤ errSq Y 0 := by
    have q := cv.2 (show ((2:ℝ) • A, (0 : Design m h)) ∈ Set.univ from trivial)
      (show ((0 : Design h n), (2:ℝ) • B) ∈ Set.univ from trivial)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    norm_num [dataLoss,smul_smul,Matrix.zero_mul,Matrix.mul_zero] at q
    linarith
  let Z := V*U*X
  have q₁ : errSq Y Z ≤ errSq Y 0 := lower U V
  have q₂ : errSq Y (-Z) ≤ errSq Y 0 := by
    simpa only [Matrix.neg_mul,Z] using lower U (-V)
  have w : Z b j ≠ 0 := by
    simpa [Z,Matrix.mul_assoc,Matrix.mul_apply,V,U,ite_mul] using he
  have pes : 0 < ips Z Z := by
    unfold ips
    exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) 
      ⟨b,Finset.mem_univ _,Finset.sum_pos' (fun j _ => mul_self_nonneg _)
        ⟨j,Finset.mem_univ _,mul_self_pos.mpr w⟩⟩
  have para : errSq Y Z + errSq Y (-Z) = 2*errSq Y 0 + 2*ips Z Z := by
    simp only [errSq,ips,Matrix.sub_apply,Matrix.neg_apply,Matrix.zero_apply,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

theorem unrot {U : Design n n} (u : ort U) (M : Design n k) :
    Uᵀ * (U * M) = M := by rw [← Matrix.mul_assoc,u.1,Matrix.one_mul]

theorem prove_claim_24 : claim_24 := by
  intro n m k l U V Q R L C W s u v q r dl dc dw T X Y F
  let Z := rectangular m s - L*W*C
  have d : diagRect Z := by
    intro a b hab
    unfold Z
    rw [Matrix.sub_apply, diagProduct (diagProduct dl dw) dc a b hab,sub_zero]
    simp [rectangular,hab]
  have f : F = Lᵀ * Z * Cᵀ := by
    unfold F X T Y Z
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub,Matrix.sub_mul,
       Matrix.mul_assoc, unrot u, unrot v, unrot q, unrot r, r.1,Matrix.mul_one]
  rw [f]
  refine ⟨diagProduct (diagProduct (diagT dl) d) (diagT dc),?_⟩
  intro i j a b ij ia ib
  have ja := ij.symm.trans ia
  have ab := ia.symm.trans ib
  have e : (Lᵀ * Z * Cᵀ) a b = L j a * C b i * (s i - L j a * W a b * C b i) := by
    rw [Matrix.mul_assoc,diagEntry (diagT dl) _ a b j ja.symm,diagEntry d _ j b i ij.symm,
      Matrix.transpose_apply,Matrix.transpose_apply]
    unfold Z
    rw [Matrix.sub_apply, Matrix.mul_assoc,diagEntry dl _ j i a ja,diagEntry dw _ a i b ab]
    simp only [rectangular,Matrix.of_apply,if_pos ij.symm]
    ring
  refine ⟨e,fun τ ht => ?_⟩
  rw [e]
  convert (((((hasDerivAt_id' (W a b)).const_mul (L j a)).mul_const (C b i)).const_sub
    (s i)).pow 2).div_const (2*τ) using 1 <;> norm_num <;> ring

theorem prove_claim_16 : claim_16 := by
  intro τ s a b ht hs hp h
  let v := fun t => a t*b t
  let f := fun t => (a (max t 0)^2 + b (max t 0)^2)/τ
  let G := fun t => ∫ x in (0:ℝ)..t, f x
  have cf : Continuous f := by
    have da : ContinuousOn a (Set.Ici 0) := by
      intro x hx; obtain ⟨_,_,u,_⟩ := h x hx; exact u.continuousAt.continuousWithinAt
    have db : ContinuousOn b (Set.Ici 0) := by
      intro x hx; obtain ⟨_,_,_,u,_⟩ := h x hx; exact u.continuousAt.continuousWithinAt
    have mh : Continuous (fun t : ℝ => max t 0) := by fun_prop
    exact (((da.comp_continuous mh (fun x => Set.mem_Ici.mpr (le_max_right x 0))).pow 2).add
      ((db.comp_continuous mh (fun x => Set.mem_Ici.mpr (le_max_right x 0))).pow 2)).div_const _
  have dG (t : ℝ) : HasDerivAt G (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _)
      cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have gg : MonotoneOn G (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) 
      (fun t _ => (dG t).continuousAt.continuousWithinAt)
      (fun t _ => (dG t).hasDerivWithinAt)
    intro t _
    unfold f; positivity
  let H := fun t => (v t-s)*Real.exp (G t)
  have dH (t : ℝ) (hx : 0 ≤ t) : HasDerivAt H 0 t := by
    obtain ⟨u,w,du,dw,hu,hw⟩ := h t hx
    have dv : HasDerivAt v (-(v t-s)*f t) t := by
      convert du.mul dw using 1
      unfold v f
      rw [max_eq_left hx]
      field_simp
      linarith [congrArg (a t * ·) hw,congrArg (b t * ·) hu]
    convert (dv.sub_const s).mul (dG t).exp using 1 <;> ring
  have c : ContinuousOn H (Set.Ici 0) := fun t hx => (dH t hx).continuousAt.continuousWithinAt
  have d : ∀ t ∈ interior (Set.Ici (0:ℝ)), HasDerivWithinAt H ((fun _ => (0:ℝ)) t) (interior (Set.Ici 0)) t :=
    fun x hx => (dH x (interior_subset hx)).hasDerivWithinAt
  have eq (t : ℝ) (hx : 0 ≤ t) : v t = s + (v 0-s)*Real.exp (-G t) := by
    have he : H t = H 0 := le_antisymm
      (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) c d (fun _ _ => le_rfl)
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)
      (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) c d (fun _ _ => le_rfl)
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)
    have z : G 0 = 0 := by simp [G]
    unfold H at he
    rw [z,Real.exp_zero,mul_one] at he
    rw [Real.exp_neg,← he,mul_inv_cancel_right₀ (Real.exp_pos _).ne']
    ring
  have ml : v 0 ≤ s → MonotoneOn v (Set.Ici 0) := by
    intro q x hx y hy l
    rw [eq x hx,eq y hy]
    exact add_le_add_right (mul_le_mul_of_nonpos_left
      (Real.exp_le_exp.mpr (neg_le_neg (gg hx hy l))) (sub_nonpos.mpr q)) _
  refine ⟨ml,?_,?_⟩
  · intro q x hx y hy l
    change v y ≤ v x
    rw [eq x hx,eq y hy]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (gg hx hy l))) (sub_nonneg.mpr q)) _
  let m := min (v 0) s
  have pm : 0 < m := lt_min hp hs
  have bd (t : ℝ) (hx : 0 ≤ t) : m ≤ v t := by
    rcases le_total (v 0) s with u|u
    · exact (min_le_left _ _).trans (ml u (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)
    rw [eq t hx]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr u) (Real.exp_pos _).le))
  have hG : Tendsto G atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_mul_const (show 0 < m/τ by positivity))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t hx
    have r := intervalIntegral.integral_mono_on (μ:=volume) hx
      (intervalIntegrable_const (c:=m/τ)) (cf.intervalIntegrable _ _) (by
        intro x hxx
        unfold f
        rw [max_eq_left hxx.1]
        apply div_le_div_of_nonneg_right _ ht.le
        have lb : m ≤ a x*b x := bd x hxx.1
        nlinarith [sq_nonneg (a x-b x)])
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at r
    exact r
  have lim := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hG).const_mul (v 0-s)).const_add s
  rw [mul_zero,add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t h0
  exact (eq t h0).symm

theorem prove_claim_21 : claim_21 := by
  intro τ s ht hs
  have z : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have den (r : ℝ) (hr : 0 < r) : Tendsto (fun e => times τ r e (r-e) / (-Real.log e))
      (𝓝[>] (0:ℝ)) (𝓝 (τ/r)) := by
    have v : Tendsto (fun e => Real.log (r-e)) (𝓝[>] (0:ℝ)) (𝓝 (Real.log r)) := by
      have d := (tendsto_const_nhds (x:=r)).sub z
      rw [sub_zero] at d
      exact d.log hr.ne'
    have ll := ((v.div_atBot Real.tendsto_log_nhdsGT_zero).const_sub 1).const_mul (τ/r)
    rw [sub_zero,mul_one] at ll
    refine ll.congr' ?_
    filter_upwards [self_mem_nhdsWithin, z.eventually (gt_mem_nhds hr),
      z.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with e hp hz ho
    have h := Set.mem_Ioi.mp hp
    have ep := sub_pos.mpr hz
    have neg := Real.log_neg h ho
    unfold times
    rw [sub_sub_cancel,Real.log_div (by positivity) (by positivity),
      Real.log_mul ep.ne' ep.ne', Real.log_mul h.ne' h.ne']
    field_simp [neg.ne]
    <;> ring
  have hs' : 0 < τ/s := by positivity
  have u : Tendsto (fun e => τ/s*Real.log (s/e) / (-Real.log e)) (𝓝[>] 0) (𝓝 (τ/s)) := by
    have l := (((tendsto_const_nhds (x:=Real.log s)).div_atBot Real.tendsto_log_nhdsGT_zero).const_sub 1).const_mul (τ/s)
    rw [sub_zero,mul_one] at l
    refine l.congr' ?_
    filter_upwards [self_mem_nhdsWithin,z.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with e hp ho
    have h := Set.mem_Ioi.mp hp
    have neg := Real.log_neg h ho
    rw [Real.log_div hs.ne' h.ne']
    field_simp [neg.ne] <;> ring
  have v : Tendsto (fun e => times τ s e (s-e) / (τ/s*Real.log (s/e))) (𝓝[>] 0) (𝓝 1) := by
    have l := (den s hs).div u hs'.ne'
    rw [div_self hs'.ne'] at l
    refine l.congr' ?_
    filter_upwards [self_mem_nhdsWithin,z.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with e hp ho
    have neg := Real.log_neg (Set.mem_Ioi.mp hp) ho
    exact div_div_div_cancel_right₀ (neg_ne_zero.mpr neg.ne) _ _
  refine ⟨v,?_,?_⟩
  · intro r hr
    have u' := (den r (hs.trans hr)).eventually_lt (den s hs) (div_lt_div_of_pos_left ht hs hr)
    filter_upwards [u',self_mem_nhdsWithin,z.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with e hl hp ho
    exact (div_lt_div_iff_of_pos_right (neg_pos.mpr (Real.log_neg (Set.mem_Ioi.mp hp) ho))).mp hl
  obtain ⟨ε,hε,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (v.abs.eventually (gt_mem_nhds (show |(1:ℝ)|<2 by norm_num)))
  refine ⟨2,ε,by norm_num,hε,fun e he hx es => ?_⟩
  have p : 0 < τ/s * Real.log (s/e) := mul_pos hs'
    (Real.log_pos ((one_lt_div he).mpr (by linarith)))
  have hy : |times τ s e (s-e) / (τ/s*Real.log (s/e))| < 2 := h ⟨he,hx⟩
  rw [abs_div,abs_of_pos p,div_lt_iff₀ p] at hy
  linarith

end Audit.A10265
