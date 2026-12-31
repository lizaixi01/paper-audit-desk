import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11382

noncomputable def adDelta (m L a b c μ : ℝ) : ℝ :=
  min ((μ - 1) * b ^ 2 / (μ * a ^ 2))
    (m / (c / 4 * a ^ 2 + μ / c * L ^ 2 / b ^ 2))

noncomputable def adMu (kf kg : ℝ) : ℝ :=
  (1 + kg ^ 2 / (2 * kf ^ 2) -
    kg / (2 * kf) * Real.sqrt (kg ^ 2 / kf ^ 2 + 4))⁻¹

noncomputable def adC (L a b μ : ℝ) : ℝ :=
  2 * Real.sqrt μ * L / (a * b)

noncomputable def adOpt (kf kg : ℝ) : ℝ :=
  1 / (2 * kf) * Real.sqrt (1 / kf ^ 2 + 4 / kg ^ 2) - 1 / (2 * kf ^ 2)

open scoped RealInnerProductSpace

noncomputable def adEnergy {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (c : ℝ) (z v : B) : ℝ := c * ‖z‖ ^ 2 + (1 / c) * ‖v‖ ^ 2

open scoped RealInnerProductSpace

abbrev AdStack (I E : Type) := PiLp 2 (fun _ : I => E)

noncomputable def adGrad {I E : Type} (g : I → E → E) (x : AdStack I E) : AdStack I E :=
  WithLp.toLp 2 (fun i => g i (x i))

def adLocal {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : I → E → ℝ) (g : I → E → E) (lo hi : I → ℝ) : Prop :=
  ∀ i, 0 < lo i ∧ 0 < hi i ∧ (∀ x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) ∧
    ∀ x y : E, lo i * ‖x - y‖ ^ 2 ≤ ⟪g i x - g i y, x - y⟫ ∧
      ‖g i x - g i y‖ ≤ hi i * ‖x - y‖

-- Arbitrary finite vertex and directed arc labels. Both orientations
-- occur, and every nontrivial vertex cut has an outgoing arc.
def adNetwork {I A : Type} (s t : A → I) : Prop :=
  (∀ e, s e ≠ t e) ∧ Function.Injective (fun e => (s e, t e)) ∧
  (∀ e, ∃ f, s f = t e ∧ t f = s e) ∧
  (∀ U : Set I, U.Nonempty → U ≠ Set.univ → ∃ e, s e ∈ U ∧ t e ∉ U)

noncomputable def adInc {I A : Type} (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s t : A → I) (sign : ℝ) :
    AdStack I E →ₗ[ℝ] AdStack A E where
  toFun x := WithLp.toLp 2 (fun e => x (s e) + sign • x (t e))
  map_add' x y := by
    apply PiLp.ext
    intro e
    change (x (s e) + y (s e)) + sign • (x (t e) + y (t e)) =
      (x (s e) + sign • x (t e)) + (y (s e) + sign • y (t e))
    rw [smul_add]
    abel
  map_smul' c x := by
    apply PiLp.ext
    intro e
    change c • x (s e) + sign • (c • x (t e)) =
      c • (x (s e) + sign • x (t e))
    rw [smul_add, smul_comm sign c]

theorem adInc_ne {I A : Type} [Nonempty A] (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {s t : A → I} (h : adNetwork s t) (sign : ℝ) :
    adInc E s t sign ≠ 0 := by
  classical
  obtain ⟨e⟩ := ‹Nonempty A›
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let x : AdStack I E := WithLp.toLp 2 (fun i => if i = s e then u else 0)
  intro hz
  have z := congrArg (fun F : AdStack I E →ₗ[ℝ] AdStack A E => F x e) hz
  change x (s e) + sign • x (t e) = 0 at z
  have h₁ : x (s e) = u := ite_eq_left rfl
  have h₂ : x (t e) = 0 := ite_eq_right (h.1 e).symm
  rw [h₁, h₂, smul_zero, add_zero] at z
  exact hu z

-- P = M_+ transpose and D = M_- transpose. The extrema are attained,
-- with the minimum taken on the orthogonal complement of ker M_-.
def adSingular {X B : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    (P D : X →ₗ[ℝ] B) (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧
  (∀ x, ‖P x‖ ≤ a * ‖x‖) ∧
  (∃ x, ‖x‖ = 1 ∧ ‖P x‖ = a) ∧
  (∀ y ∈ LinearMap.range D, b * ‖y‖ ≤ ‖D.adjoint y‖) ∧
  (∃ y ∈ LinearMap.range D, ‖y‖ = 1 ∧ ‖D.adjoint y‖ = b)

def adKkt {X B : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    (P D : X →ₗ[ℝ] B) (G : X → X) (xs : X) (zs vs : B) : Prop :=
  vs ∈ LinearMap.range D ∧ G xs + D.adjoint vs = 0 ∧
    D xs = 0 ∧ zs = (1 / 2 : ℝ) • P xs

def adRun {X B : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    (P D : X →ₗ[ℝ] B) (G : X → X) (c : ℝ)
    (x : ℕ → X) (z v : ℕ → B) : Prop :=
  v 0 ∈ LinearMap.range D ∧
  ∀ k : ℕ, G (x (k+1)) + D.adjoint (v (k+1)) - c • P.adjoint (z k - z (k+1)) = 0 ∧
    v (k+1) - v k = (c / 2) • D (x (k+1)) ∧ z k = (1 / 2 : ℝ) • P (x k)

theorem adStackBounds {I E : Type} [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : I → E → ℝ} {g : I → E → E} {lo hi : I → ℝ} (hf : adLocal f g lo hi)
    (x y : AdStack I E) :
    let m := Finset.univ.inf' Finset.univ_nonempty lo
    let L := Finset.univ.sup' Finset.univ_nonempty hi
    0 < m ∧ 0 < L ∧
    m * ‖x - y‖ ^ 2 ≤ ⟪adGrad g x - adGrad g y, x - y⟫ ∧
    ‖adGrad g x - adGrad g y‖ ≤ L * ‖x - y‖ := by
  intro m L
  have hm : 0 < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ => (hf i).1
  have hL : 0 < L := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (hf i).2.1.trans_le (Finset.le_sup' hi (Finset.mem_univ i))
  refine ⟨hm, hL, ?_, ?_⟩
  · rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, PiLp.inner_apply]
    apply Finset.sum_le_sum
    intro i hi'
    have hmi : m ≤ lo i := Finset.inf'_le lo hi'
    exact (mul_le_mul_of_nonneg_right hmi (sq_nonneg ‖x i - y i‖)).trans
      ((hf i).2.2.2 (x i) (y i)).1
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _))).mp
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi'
    have hLi : hi i ≤ L := Finset.le_sup' hi hi'
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _))).mpr
      (((hf i).2.2.2 (x i) (y i)).2.trans (mul_le_mul_of_nonneg_right hLi (norm_nonneg _)))

theorem adSumDerivative {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : I → E → ℝ} {g : I → E → E} {lo hi : I → ℝ} (hf : adLocal f g lo hi) :
    ∀ x : AdStack I E, HasFDerivAt (fun y : AdStack I E => ∑ i, f i (y i))
      (innerSL ℝ (adGrad g x)) x := by
  intro x
  let P : I → AdStack I E →L[ℝ] E := fun i => PiLp.proj 2 (fun _ : I => E) i
  have h : innerSL ℝ (adGrad g x) = ∑ i, (innerSL ℝ (g i (x i))).comp (P i) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [innerSL_apply_apply, PiLp.inner_apply, sum_apply]
    rfl
  rw [h]
  exact HasFDerivAt.fun_sum (A := fun i => f i ∘ P i) fun i _ =>
    ((hf i).2.2.1 (x i)).comp_continuousLinearMap (P i) x

theorem adSpectrumExists {X B : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [FiniteDimensional ℝ B] (P D : X →ₗ[ℝ] B) (hp : P ≠ 0) (hd : D ≠ 0) :
    ∃ a b : ℝ, adSingular P D a b := by
  obtain ⟨p, hp'⟩ : ∃ p, P p ≠ 0 := not_forall.mp fun h => hp (LinearMap.ext h)
  obtain ⟨d, hd'⟩ : ∃ d, D d ≠ 0 := not_forall.mp fun h => hd (LinearMap.ext h)
  have hpn : p ≠ 0 := fun h => hp' (h ▸ P.map_zero)
  have hX : (Metric.sphere (0 : X) 1).Nonempty :=
    ⟨‖p‖⁻¹ • p, by simp [norm_smul, hpn]⟩
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : X) 1).exists_isMaxOn hX
    P.continuous_of_finiteDimensional.norm.continuousOn
  have upper (t : X) : ‖P t‖ ≤ ‖P x‖ * ‖t‖ := by
    by_cases ht : t = 0
    · simp [ht]
    have h : ‖P (‖t‖⁻¹ • t)‖ ≤ ‖P x‖ :=
      isMaxOn_iff.mp hmax _ (by simp [norm_smul, ht])
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div] at h
    exact (div_le_iff₀ (norm_pos_iff.mpr ht)).mp h
  have hB : (Metric.sphere (0 : B) 1 ∩ (D.range : Set B)).Nonempty :=
    ⟨‖D d‖⁻¹ • D d, by simp [norm_smul, hd'], D.range.smul_mem _ ⟨d, rfl⟩⟩
  obtain ⟨y, ⟨hy, hyr⟩, hmin⟩ :=
    ((isCompact_sphere (0 : B) 1).inter_right D.range.isClosed_of_finiteDimensional).exists_isMinOn
      hB D.adjoint.continuous_of_finiteDimensional.norm.continuousOn
  have hy1 : ‖y‖ = 1 := by simpa using hy
  refine ⟨‖P x‖, ‖D.adjoint y‖, ?_, ?_, upper, ⟨x, by simpa using hx, rfl⟩, ?_,
    ⟨y, hyr, hy1, rfl⟩⟩
  · exact pos_of_mul_pos_left ((norm_pos_iff.mpr hp').trans_le (upper p)) (norm_nonneg _)
  · apply norm_pos_iff.mpr
    intro hz
    obtain ⟨u, hu⟩ := hyr
    have hy0 : y = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      calc
        inner ℝ y y = inner ℝ (D u) y := by rw [hu]
        _ = inner ℝ u (D.adjoint y) := (D.adjoint_inner_right u y).symm
        _ = 0 := by rw [hz, inner_zero_right]
    simp [hy0] at hy1
  · intro t ht
    by_cases h0 : t = 0
    · simp [h0]
    have h : ‖D.adjoint y‖ ≤ ‖D.adjoint (‖t‖⁻¹ • t)‖ :=
      isMinOn_iff.mp hmin _ ⟨by simp [norm_smul, h0], D.range.smul_mem _ ht⟩
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div] at h
    exact (le_div_iff₀ (norm_pos_iff.mpr h0)).mp h

open scoped RealInnerProductSpace

theorem adAdjointBound {X B : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {P : X →ₗ[ℝ] B} {a : ℝ} (ha : 0 < a) (hp : ∀ x, ‖P x‖ ≤ a * ‖x‖)
    (v : B) : ‖P.adjoint v‖ ≤ a * ‖v‖ := by
  by_cases hz : P.adjoint v = 0
  · rw [hz, norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  calc
    ‖P.adjoint v‖ * ‖P.adjoint v‖ = ⟪P.adjoint v, P.adjoint v⟫ := by
      rw [real_inner_self_eq_norm_sq, pow_two]
    _ = ⟪v, P (P.adjoint v)⟫ := LinearMap.adjoint_inner_left P _ _
    _ ≤ ‖v‖ * ‖P (P.adjoint v)‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (a * ‖P.adjoint v‖) := mul_le_mul_of_nonneg_left (hp _) (norm_nonneg _)
    _ = _ := by ring

theorem adInRange {X B : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {P D : X →ₗ[ℝ] B} {G : X → X} {c : ℝ} {x : ℕ → X} {z v : ℕ → B}
    (hr : adRun P D G c x z v) (k : ℕ) : v k ∈ LinearMap.range D := by
  induction k with
  | zero => exact hr.1
  | succ k ih =>
    have h : v (k+1) - v k ∈ LinearMap.range D := by
      rw [(hr.2 k).2.1]
      exact (LinearMap.range D).smul_mem _ (LinearMap.mem_range_self D _)
    exact sub_add_cancel (v (k+1)) (v k) ▸ (LinearMap.range D).add_mem h ih

theorem adRelations {X B : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {P D : X →ₗ[ℝ] B} {G : X → X} {c : ℝ} {x : ℕ → X} {z v : ℕ → B}
    {xs : X} {zs vs : B} (hr : adRun P D G c x z v)
    (hk : adKkt P D G xs zs vs) (k : ℕ) :
    let dx := x (k+1) - xs
    let dv := v (k+1) - vs
    let dz := z (k+1) - zs
    let prevZ := z k - zs
    let prevV := v k - vs
    G (x (k+1)) - G xs + D.adjoint dv - c • P.adjoint (prevZ - dz) = 0 ∧
    dv - prevV = (c / 2) • D dx ∧ dz = (1 / 2 : ℝ) • P dx := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_sub_sub_cancel_right, map_sub]
    calc
      _ = (G (x (k+1)) + D.adjoint (v (k+1)) - c • P.adjoint (z k - z (k+1))) -
          (G xs + D.adjoint vs) := by abel
      _ = 0 := by rw [(hr.2 k).1, hk.2.1, sub_zero]
  · rw [sub_sub_sub_cancel_right, map_sub, hk.2.2.1, sub_zero, (hr.2 k).2.1]
  · rw [(hr.2 (k+1)).2.2, hk.2.2.2, map_sub, smul_sub]

theorem adGap {X B : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {P D : X →ₗ[ℝ] B} {c : ℝ} (hc : 0 < c)
    {x g : X} {z v w u : B}
    (hg : g + D.adjoint v - c • P.adjoint (w - z) = 0)
    (hv : v - u = (c / 2) • D x) (hz : z = (1 / 2 : ℝ) • P x) :
    ⟪g, x⟫ + (2 / c) * ⟪v, v - u⟫ - 2 * c * ⟪w - z, z⟫ = 0 := by
  have h := congrArg (fun y : X => ⟪y, x⟫) hg
  rw [inner_sub_left, inner_add_left, real_inner_smul_left,
    LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left, inner_zero_left] at h
  have hv' : (2 / c) * ⟪v, v - u⟫ = ⟪v, D x⟫ := by
    rw [hv, real_inner_smul_right]
    field_simp
  have hz' : 2 * c * ⟪w - z, z⟫ = c * ⟪w - z, P x⟫ := by
    rw [hz, real_inner_smul_right]
    ring
  rw [hv', hz']
  exact h

-- The two conjugate expressions are reciprocal. The larger one is √μ.
theorem adOptRoot (f g : ℝ) (hf : 0 < f) (hg : 0 < g) :
    ∃ u : ℝ, 0 < u ∧ 1 < u ^ 2 ∧ u ^ 2 - 1 = g / f * u ∧
      adMu f g = u ^ 2 ∧ adOpt f g = 1 / (f * g * u) := by
  let r := g / f
  let s := Real.sqrt (r ^ 2 + 4)
  let u := (r + s) / 2
  let v := (s - r) / 2
  have hr : 0 < r := div_pos hg hf
  have hs : s ^ 2 = r ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hu : 0 < u := div_pos (add_pos_of_pos_of_nonneg hr hs₀) (by norm_num)
  have hq : u ^ 2 - 1 = r * u := by
    dsimp only [u]
    linarith only [hs]
  have hv : v = 1 / u := by
    apply (eq_div_iff hu.ne').2
    dsimp only [u, v]
    linarith only [hs]
  refine ⟨u, hu, sub_pos.mp (hq.symm ▸ mul_pos hr hu : 0 < u ^ 2 - 1), hq, ?_, ?_⟩
  · have hrad : g ^ 2 / f ^ 2 = r ^ 2 := (div_pow g f 2).symm
    have hhalf : g ^ 2 / (2 * f ^ 2) = r ^ 2 / 2 := by
      rw [← hrad, div_div, mul_comm (f ^ 2) 2]
    have hcoef : g / (2 * f) = r / 2 := by
      dsimp only [r]
      rw [div_div, mul_comm f 2]
    have hbase : 1 + r ^ 2 / 2 - r / 2 * s = v ^ 2 := by
      dsimp only [v]
      linarith only [hs]
    rw [adMu, hhalf, hcoef, hrad, hbase, hv, one_div, inv_pow, inv_inv]
  · have hrad : Real.sqrt (1 / f ^ 2 + 4 / g ^ 2) = s / g := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg hs₀ hg.le)).2
      rw [div_pow, hs]
      dsimp only [r]
      field_simp
    calc
      adOpt f g = v / (f * g) := by
        rw [adOpt, hrad]
        dsimp only [v, r]
        field_simp
      _ = 1 / (f * g * u) := by rw [hv, div_div, mul_comm u (f * g)]

-- The remainder vanishes at c = 2 v L / (a b), where v² = μ.
theorem adOptDenom (L a b c μ v : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hv : v ^ 2 = μ) :
    c / 4 * a ^ 2 + μ / c * L ^ 2 / b ^ 2 =
      v * L * a / b + (c * a * b - 2 * v * L) ^ 2 / (4 * c * b ^ 2) := by
  rw [← hv]
  field_simp
  ring

theorem adOptFirst (a b x y : ℝ) (ha : 0 < a) (hx : 0 < x) (hxy : x ≤ y) :
    (x - 1) * b ^ 2 / (x * a ^ 2) ≤ (y - 1) * b ^ 2 / (y * a ^ 2) := by
  have hy := hx.trans_le hxy
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (mul_nonneg (sq_nonneg a) (sq_nonneg b))]

-- On the upper side of the crossing, the second term controls every c.
theorem adOptSecond (m L a b c μ u : ℝ) (hm : 0 < m) (hL : 0 < L)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hle : u ^ 2 ≤ μ) :
    m / (c / 4 * a ^ 2 + μ / c * L ^ 2 / b ^ 2) ≤ m / (u * L * a / b) := by
  have hroot : u ≤ Real.sqrt μ := by
    simpa only [Real.sqrt_sq hu.le] using Real.sqrt_le_sqrt hle
  have hμ : 0 ≤ μ := (sq_nonneg u).trans hle
  rw [adOptDenom L a b c μ (Real.sqrt μ) hb hc (Real.sq_sqrt hμ)]
  apply div_le_div_of_nonneg_left hm.le (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hroot hL.le) ha.le) hb.le

theorem adOptimum (m L a b : ℝ) (hm : 0 < m) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) :
    let μ := adMu (L / m) (a / b)
    let c := adC L a b μ
    let δ := adOpt (L / m) (a / b)
    1 < μ ∧ 0 < c ∧ 0 < δ ∧ adDelta m L a b c μ = δ ∧
    ∀ c' μ' : ℝ, 0 < c' → 1 < μ' → adDelta m L a b c' μ' ≤ δ := by
  obtain ⟨u, hu, hμ, hcross, hformula, hvalue⟩ :=
    adOptRoot (L / m) (a / b) (div_pos hL hm) (div_pos ha hb)
  dsimp only
  rw [hformula, hvalue]
  have hc : 0 < adC L a b (u ^ 2) := by
    rw [adC, Real.sqrt_sq hu.le]
    positivity
  have hfirst : (u ^ 2 - 1) * b ^ 2 / (u ^ 2 * a ^ 2) =
      1 / (L / m * (a / b) * u) := by
    rw [hcross]
    field_simp
  have hsecond : m / (u * L * a / b) = 1 / (L / m * (a / b) * u) := by
    field_simp
  refine ⟨hμ, hc, by positivity, ?_, ?_⟩
  · have hzero : adC L a b (u ^ 2) * a * b - 2 * u * L = 0 := by
      rw [adC, Real.sqrt_sq hu.le, mul_assoc (_ / _) a b,
        div_mul_cancel₀ _ (mul_pos ha hb).ne', sub_self]
    rw [adDelta, hfirst, adOptDenom L a b _ _ u hb hc rfl, hzero,
      zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, hsecond, min_self]
  · intro c' μ' hc' hμ'
    rw [adDelta]
    rcases le_total μ' (u ^ 2) with h | h
    · exact (min_le_left _ _).trans
        ((adOptFirst a b μ' _ ha (zero_lt_one.trans hμ') h).trans_eq hfirst)
    · exact (min_le_right _ _).trans
        ((adOptSecond m L a b c' μ' u hm hL ha hb hc' hu h).trans_eq hsecond)

theorem adEnergyStep {X B : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (m c : ℝ) (hm : 0 < m) (hc : 0 < c) (x g : X) (z v w u : B)
    (hstrong : m * ‖x‖ ^ 2 ≤ ⟪g, x⟫)
    (heq : ⟪g, x⟫ + (2 / c) * ⟪v, v - u⟫ - 2 * c * ⟪w - z, z⟫ = 0) :
    m * ‖x‖ ^ 2 + adEnergy c z v + adEnergy c (w - z) (u - v) ≤ adEnergy c w u ∧
    ‖x‖ ^ 2 ≤ (1 / m) * adEnergy c w u := by
  have descent : m * ‖x‖ ^ 2 + adEnergy c z v + adEnergy c (w - z) (u - v) ≤
      adEnergy c w u := by
    unfold adEnergy
    rw [norm_sub_sq_real, norm_sub_sq_real]
    rw [inner_sub_right, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm u v] at heq
    simp only [div_eq_mul_inv] at heq ⊢
    linarith only [hstrong, heq]
  refine ⟨descent, ?_⟩
  have nonneg (a b : B) : 0 ≤ adEnergy c a b := by
    unfold adEnergy
    positivity
  rw [one_div, le_inv_mul_iff₀ hm]
  linarith only [descent, nonneg z v, nonneg (w-z) (u-v)]

theorem adContractStep {X B : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (m L a b c μ : ℝ) (hm : 0 < m) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hμ : 1 < μ) (x g p q : X) (z v w u : B)
    (hs : m * ‖x‖ ^ 2 + adEnergy c z v + adEnergy c (w - z) (u - v) ≤ adEnergy c w u)
    (hz : 2 * ‖z‖ ≤ a * ‖x‖) (hp : ‖p‖ ≤ a * ‖w - z‖)
    (hq : b * ‖v‖ ≤ ‖q‖) (hg : ‖g‖ ≤ L * ‖x‖) (heq : g + q - c • p = 0) :
    0 < adDelta m L a b c μ ∧
    adEnergy c z v ≤ (1 / (1 + adDelta m L a b c μ)) * adEnergy c w u := by
  have hμ₀ : 0 < μ := zero_lt_one.trans hμ
  have hμ₁ : 0 < μ - 1 := sub_pos.mpr hμ
  let δ := adDelta m L a b c μ
  let A := μ * a ^ 2 / ((μ - 1) * b ^ 2)
  let D := c / 4 * a ^ 2 + μ / c * L ^ 2 / b ^ 2
  have hD : 0 < D := by unfold D; positivity
  have hδ : 0 < δ := by
    unfold δ adDelta
    exact lt_min (div_pos (mul_pos hμ₁ (pow_pos hb 2)) (mul_pos hμ₀ (pow_pos ha 2)))
      (div_pos hm hD)
  have hAδ : δ * A ≤ 1 := by
    unfold A
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hμ₁ (pow_pos hb 2)), one_mul]
    exact (le_div_iff₀ (mul_pos hμ₀ (pow_pos ha 2))).mp (min_le_left _ _)
  have hDδ : δ * D ≤ m := (le_div_iff₀ hD).mp (min_le_right _ _)
  have hzSq : c * ‖z‖ ^ 2 ≤ c / 4 * a ^ 2 * ‖x‖ ^ 2 := by
    calc
      _ = c / 4 * (2 * ‖z‖) ^ 2 := by ring
      _ ≤ c / 4 * (a * ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz 2) (by positivity)
      _ = _ := by ring
  have hv : b * ‖v‖ ≤ c * (a * ‖w - z‖) + L * ‖x‖ := by
    have hq' : q = c • p - g := eq_sub_iff_add_eq.mpr
      ((add_comm q g).trans (sub_eq_zero.mp heq))
    calc
      _ ≤ ‖q‖ := hq
      _ ≤ ‖c • p‖ + ‖g‖ := by rw [hq']; exact norm_sub_le _ _
      _ = c * ‖p‖ + ‖g‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hp hc.le) hg
  have hyoung (s t : ℝ) : (s + t) ^ 2 ≤ μ / (μ - 1) * s ^ 2 + μ * t ^ 2 := by
    apply (mul_le_mul_iff_right₀ hμ₁).mp
    rw [mul_add (μ - 1), ← mul_assoc (μ - 1), mul_div_cancel₀ _ hμ₁.ne']
    linarith only [sq_nonneg (s - (μ - 1) * t)]
  have hvSq : 1 / c * ‖v‖ ^ 2 ≤
      c * A * ‖w - z‖ ^ 2 + μ / c * L ^ 2 / b ^ 2 * ‖x‖ ^ 2 := by
    calc
      _ = 1 / (c * b ^ 2) * (b * ‖v‖) ^ 2 := by field_simp
      _ ≤ 1 / (c * b ^ 2) *
          (μ / (μ - 1) * (c * (a * ‖w - z‖)) ^ 2 + μ * (L * ‖x‖) ^ 2) :=
        mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (by positivity) hv 2).trans (hyoung _ _)) (by positivity)
      _ = _ := by unfold A; field_simp
  have henergy : adEnergy c z v ≤ D * ‖x‖ ^ 2 + c * A * ‖w - z‖ ^ 2 := by
    exact (add_le_add hzSq hvSq).trans_eq (by unfold D; ring)
  have hdrop : δ * adEnergy c z v ≤ m * ‖x‖ ^ 2 + c * ‖w - z‖ ^ 2 := by
    calc
      _ ≤ δ * (D * ‖x‖ ^ 2 + c * A * ‖w - z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left henergy hδ.le
      _ = δ * D * ‖x‖ ^ 2 + δ * A * (c * ‖w - z‖ ^ 2) := by ring
      _ ≤ m * ‖x‖ ^ 2 + 1 * (c * ‖w - z‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hDδ (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hAδ (by positivity))
      _ = _ := by rw [one_mul]
  refine ⟨hδ, ?_⟩
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀' (add_pos zero_lt_one hδ), add_mul, one_mul]
  apply le_trans _ hs
  have hdiff : c * ‖w - z‖ ^ 2 ≤ adEnergy c (w - z) (u - v) :=
    le_add_of_nonneg_right (mul_nonneg (one_div_pos.mpr hc).le (sq_nonneg _))
  linarith only [hdrop, hdiff]

open scoped RealInnerProductSpace

-- Both displayed one-step estimates, for every step and every admissible choice of parameters.
theorem adBounds {X B : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {P D : X →ₗ[ℝ] B} {a b m L c μ : ℝ} {G : X → X}
    {x : ℕ → X} {z v : ℕ → B} {xs : X} {zs vs : B}
    (hs : adSingular P D a b) (hc : 0 < c) (hμ : 1 < μ)
    (hk : adKkt P D G xs zs vs) (hr : adRun P D G c x z v)
    (hG : ∀ y, 0 < m ∧ 0 < L ∧ m * ‖y - xs‖ ^ 2 ≤ ⟪G y - G xs, y - xs⟫ ∧
      ‖G y - G xs‖ ≤ L * ‖y - xs‖) (k : ℕ) :
    adEnergy c (z (k+1) - zs) (v (k+1) - vs) ≤
      (1 / (1 + adDelta m L a b c μ)) * adEnergy c (z k - zs) (v k - vs) ∧
    ‖x (k+1) - xs‖ ^ 2 ≤ (1 / m) * adEnergy c (z k - zs) (v k - vs) := by
  obtain ⟨ha, hb, hP, _, hD, _⟩ := hs
  obtain ⟨hm, hL, hstrong, hlip⟩ := hG (x (k+1))
  obtain ⟨heq, hv, hz⟩ := adRelations hr hk k
  have hinner := adGap hc heq hv hz
  obtain ⟨hdesc, hx⟩ := adEnergyStep m c hm hc _ _ _ _ _ _ hstrong hinner
  have hbound : 2 * ‖z (k+1) - zs‖ ≤ a * ‖x (k+1) - xs‖ := by
    rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [hP (x (k+1) - xs)]
  have hv' := hD _ ((LinearMap.range D).sub_mem (adInRange hr (k+1)) hk.1)
  have hz' := adAdjointBound ha hP (z k - zs - (z (k+1) - zs))
  have hcon := adContractStep m L a b c μ hm hL ha hb hc hμ
    _ _ _ _ _ _ _ _ hdesc hbound hz' hv' hlip heq
  exact ⟨hcon.2, hx⟩

-- In a nonempty arc network of positive local dimension the two exact
-- spectral parameters are always available. This is a supporting lemma.
theorem adGraphSpectrum {I A E : Type} [Fintype I] [Fintype A] [Nonempty A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {s t : A → I} (h : adNetwork s t) :
    ∃ a b : ℝ, adSingular (adInc E s t 1) (adInc E s t (-1)) a b :=
  adSpectrumExists _ _ (adInc_ne E h 1) (adInc_ne E h (-1))

-- Theorem 2. Parameter optimization is separate from the guarantee
-- about each actual trajectory of (7) with a KKT optimal triple (11).
-- [REPAIR] Positive local dimension and a nonempty arc set make the
-- minimum nonzero singular value and the denominators in (14)-(18) defined.
def claim_1 : Prop :=
  ∀ (I A E : Type) [Fintype I] [Nonempty I] [Fintype A] [Nonempty A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (s t : A → I), adNetwork s t →
    ∀ (f : I → E → ℝ) (g : I → E → E) (lo hi : I → ℝ), adLocal f g lo hi →
    let P := adInc E s t 1
    let D := adInc E s t (-1)
    ∀ a' b' : ℝ, adSingular P D a' b' →
        let m := Finset.univ.inf' Finset.univ_nonempty lo
        let L := Finset.univ.sup' Finset.univ_nonempty hi
        let μ := adMu (L / m) (a' / b')
        let c := adC L a' b' μ
        let δ := adOpt (L / m) (a' / b')
        1 < μ ∧ 0 < c ∧ 0 < δ ∧ adDelta m L a' b' c μ = δ ∧
        (∀ c' μ' : ℝ, 0 < c' → 1 < μ' → adDelta m L a' b' c' μ' ≤ δ) ∧
        ∀ (xs : AdStack I E) (zs vs : AdStack A E)
          (x : ℕ → AdStack I E) (z v : ℕ → AdStack A E),
          adKkt P D (adGrad g) xs zs vs → adRun P D (adGrad g) c x z v →
          ∀ k : ℕ, ‖x (k+1) - xs‖ ^ 2 ≤ (1 / m) * adEnergy c (z k - zs) (v k - vs)

theorem prove_claim_1 : claim_1 := by
  intro I A E _ _ _ _ _ _ _ _ s t _ f g lo hi hlocal P D a' b' h
  let m := Finset.univ.inf' Finset.univ_nonempty lo
  let L := Finset.univ.sup' Finset.univ_nonempty hi
  have hboth := adStackBounds hlocal 0 0
  obtain ⟨hμ, hc, hδ, he, hmax⟩ := adOptimum m L a' b' hboth.1 hboth.2.1 h.1 h.2.1
  refine ⟨hμ, hc, hδ, he, hmax, ?_⟩
  intro xs zs vs x z v hk hr k
  exact (adBounds (m := m) (L := L) h hc hμ hk hr (fun y => adStackBounds hlocal y xs) k).2

end Audit.A11382
