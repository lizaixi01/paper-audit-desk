import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11414

open Filter Topology
open scoped BigOperators RealInnerProductSpace

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def davg (x : Fin n → E) : E := (n : ℝ)⁻¹ • ∑ i, x i

noncomputable def dnorm (x : Fin n → E) : ℝ := ‖WithLp.toLp 2 x‖

noncomputable def dmix (W : Fin n → Fin n → ℝ) (x : Fin n → E) (i : Fin n) : E :=
  ∑ j, W i j • x j

noncomputable def dform (W : Fin n → Fin n → ℝ) (x : Fin n → E) : ℝ :=
  ∑ i, ⟪x i, dmix W x i⟫

-- The Rayleigh bounds of W and the norm of W minus the consensus projector,
-- on stacked vectors. Equality at nonzero vectors specifies the exact extrema.
structure DGD (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  size : 2 ≤ n
  W : Fin n → Fin n → ℝ
  symm : ∀ i j, W i j = W j i
  nonneg : ∀ i j, 0 ≤ W i j
  row : ∀ i, ∑ j, W i j = 1
  col : ∀ j, ∑ i, W i j = 1
  lam : ℝ
  lo : ∀ x : Fin n → E, lam * (∑ i, ‖x i‖^2) ≤ dform W x
  hi : ∀ x : Fin n → E, dform W x ≤ ∑ i, ‖x i‖^2
  sharpLo : ∃ x : Fin n → E, x ≠ 0 ∧ lam * (∑ i, ‖x i‖^2) = dform W x
  beta : ℝ
  bnn : 0 ≤ beta
  blt : beta < 1
  spec : ∀ x : Fin n → E, dnorm (fun i => dmix W x i - davg x) ≤ beta * dnorm x
  sharpSpec : ∃ x : Fin n → E, x ≠ 0 ∧ dnorm (fun i => dmix W x i - davg x) = beta * dnorm x
  f : Fin n → E → ℝ
  g : Fin n → E → E
  L : Fin n → ℝ
  Lpos : ∀ i, 0 < L i
  Lh : ℝ
  Lmax : IsGreatest (Set.range L) Lh
  cvx : ∀ i, ConvexOn ℝ Set.univ (f i)
  grad : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x
  lip : ∀ i x y, ‖g i x - g i y‖ ≤ L i * ‖x - y‖
  infVal : Fin n → ℝ
  glb : ∀ i, IsGLB (Set.range (f i)) (infVal i)
  proj : E → E
  opt : ∀ x y, (∑ i, f i (proj x)) ≤ ∑ i, f i y
  near : ∀ x y, (∀ z, (∑ i, f i y) ≤ ∑ i, f i z) → ‖x - proj x‖ ≤ ‖x - y‖

noncomputable def DGD.D (P : DGD n E) : ℝ :=
  Real.sqrt (2 * P.Lh * ∑ i, (P.f i 0 - P.infVal i))

noncomputable def DGD.Lbar (P : DGD n E) : ℝ := (n : ℝ)⁻¹ * ∑ i, P.L i

noncomputable def DGD.G (P : DGD n E) (x : E) : E := ∑ i, P.g i x

noncomputable def DGD.gbar (P : DGD n E) (x : E) : E := (n : ℝ)⁻¹ • P.G x

noncomputable def DGD.h (P : DGD n E) (x : Fin n → E) (i : Fin n) : E := P.g i (x i)

noncomputable def DGD.err (P : DGD n E) (x : Fin n → E) : ℝ := ‖davg x - P.proj (davg x)‖

def DGD.run (P : DGD n E) (a : ℝ) (x : ℕ → Fin n → E) : Prop :=
  (∀ i, x 0 i = 0) ∧ ∀ k i, x (k+1) i = dmix P.W (x k) i - a • P.h (x k) i

def DGD.curve (P : DGD n E) (c₁ c₂ : ℝ) : Prop :=
  (∃ m : ℝ, 0 < m ∧ (∀ x y, m * ‖x-y‖^2 ≤ ⟪P.G x - P.G y, x-y⟫) ∧
    c₁ = 1 / (m / n + P.Lbar) ∧ c₂ = (m / n) * P.Lbar / (m / n + P.Lbar)) ∨
  (∃ v θ : ℝ, 0 < v ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
    (∀ x, v * ‖x-P.proj x‖^2 ≤ ⟪P.G x - P.G (P.proj x), x-P.proj x⟫) ∧
    c₁ = θ / P.Lbar ∧ c₂ = (1-θ) * (v / n))

noncomputable def dC3sq (a c δ : ℝ) := 1 - a*c + a*δ - a^2*δ*c

noncomputable def DGD.C4sq (P : DGD n E) (a δ : ℝ) : ℝ :=
  a^3 * (a + δ⁻¹) * (P.Lh^2 * P.D^2) / (1-P.beta)^2

-- [REPAIR] Lines 339-345, 428-435 and 644 require at least two nodes for λ₂, positive dimension for the stacked spectral extrema and a positive fixed descent step. Zero initialization continues throughout.
-- [REPAIR] Lines 578-579 and 628 use local minimizers. To test the printed assertion even when all its terms are defined, require attainment for Theorem 1. Its counterexample satisfies this stronger premise.
def claim_1 : Prop :=
  ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (P : DGD n E) (a : ℝ),
    0 < a → a ≤ (1 + P.lam) / P.Lh → ∀ x, P.run a x →
    (∀ i, ∃ z, P.f i z = P.infVal i) →
    (∀ i, ∃ y, Tendsto (fun k => x k i) atTop (𝓝 y)) ∧
    ∀ k : ℕ, 1 ≤ k → dnorm (P.h (x k)) ≤ P.D

-- [REPAIR] Lines 973-987 and 1049-1056 keep the positive fixed step and zero start (644). For D use the infima, agreeing with the minima when attained. Lower boundedness alone in 430 does not guarantee attainment.
-- [REPAIR] Lines 962-963 and 984-987 retain both θ endpoints in the recurrence. The special δ requires c₂ > 0 and a*c₂ < 1 to be defined and positive. At θ = 1 it would be zero.
-- [REPAIR] Lines 1024-1026 need care for a constant objective. Its restricted modulus can be arbitrary. The guard a*c₂ < 1 is automatic off this degenerate case, as proved below.
-- [REPAIR] Lines 987 and 1034 use big O. Give the stronger explicit coefficient 2 Lh D / c₂, uniform in positive allowed step and iteration for fixed problem and curvature parameters.
def claim_2 : Prop :=
  ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (P : DGD n E) (a c₁ c₂ : ℝ),
    P.curve c₁ c₂ → 0 < a → a ≤ min ((1 + P.lam) / P.Lh) c₁ →
    ∀ x, P.run a x →
    (∀ δ : ℝ, 0 < δ → ∀ k : ℕ,
      P.err (x (k+1)) ^ 2 ≤ dC3sq a c₂ δ * P.err (x k) ^ 2 + P.C4sq a δ) ∧
    (0 < c₂ → a * c₂ < 1 →
      let δ := c₂ / (2 * (1-a*c₂))
      let r := Real.sqrt (dC3sq a c₂ δ)
      0 < δ ∧ dC3sq a c₂ δ = 1 - a*c₂/2 ∧ 0 < r ∧ r < 1 ∧
        ∀ k : ℕ, P.err (x k) ≤ r ^ k * P.err (x 0) + (2 * P.Lh * P.D / c₂) * (a / (1-P.beta)))

-- [REPAIR] Lines 1049-1056 use real c₃ and divide by √(1-c₃²). Take all positive δ for which 0 ≤ c₃² < 1, including the special choice of Theorem 3 when defined and positive.
def claim_3 : Prop :=
  ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (P : DGD n E) (a c₁ c₂ : ℝ),
    P.curve c₁ c₂ → 0 < a → a < min ((1 + P.lam) / P.Lh) c₁ →
    ∀ x, P.run a x → ∀ δ : ℝ, 0 < δ → 0 ≤ dC3sq a c₂ δ → dC3sq a c₂ δ < 1 →
    ∀ (k : ℕ) (i : Fin n), ‖x k i - P.proj (davg (x k))‖ ≤
      Real.sqrt (dC3sq a c₂ δ) ^ k * ‖P.proj (davg (x 0))‖ +
      Real.sqrt (P.C4sq a δ) / Real.sqrt (1 - dC3sq a c₂ δ) + a * P.D / (1-P.beta)

theorem DGD.npos (P : DGD n E) : 0 < (n : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) P.size

theorem DGD.Lle (P : DGD n E) (i : Fin n) : P.L i ≤ P.Lh := P.Lmax.2 ⟨i, rfl⟩

theorem DGD.Lhpos (P : DGD n E) : 0 < P.Lh := by
  obtain ⟨i, hi⟩ := P.Lmax.1
  exact hi ▸ P.Lpos i

theorem DGD.Lbpos (P : DGD n E) : 0 < P.Lbar := by
  have : NeZero n := ⟨(lt_of_lt_of_le (by decide : 0 < 2) P.size).ne'⟩
  exact mul_pos (inv_pos.mpr P.npos) (Finset.sum_pos (fun i _ => P.Lpos i) Finset.univ_nonempty)

theorem DGD.Dnn (P : DGD n E) : 0 ≤ P.D := Real.sqrt_nonneg _

theorem dnorm_sq {U : Type} [NormedAddCommGroup U] (x : Fin n → U) :
    dnorm x ^ 2 = ∑ i, ‖x i‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ (WithLp.toLp 2 x)

-- Two averaging agents with opposite local minimizers.
noncomputable def edgeShift (i : Fin 2) : ℝ := if i = 0 then 1 else -1

noncomputable def edgeW (_ _ : Fin 2) : ℝ := 1 / 2

theorem edgeShift_ne : edgeShift ≠ 0 := by
  intro h
  have hz := congrFun h 0
  norm_num [edgeShift] at hz

theorem edgeForm (x : Fin 2 → ℝ) : dform edgeW x = (x 0 + x 1)^2 / 2 := by
  simp only [dform, dmix, Fin.sum_univ_two, edgeW, smul_eq_mul, Real.inner_apply]
  ring

theorem edgeSpec (x : Fin 2 → ℝ) :
    dnorm (fun i => dmix edgeW x i - davg x) = 0 * dnorm x := by
  have h : (fun i => dmix edgeW x i - davg x) = 0 := by
    funext i
    simp [dmix, davg, edgeW, Fin.sum_univ_two, smul_eq_mul]
    ring
  rw [h]
  simp [dnorm]

theorem edgeConvex (s : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ => (x - s)^2 / 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))
  rw [hb'] at h ⊢
  linarith only [h]

theorem edgeGradient (s x : ℝ) :
    HasFDerivAt (fun t : ℝ => (t - s)^2 / 2) (innerSL ℝ (x - s)) x := by
  rw [hasFDerivAt_iff_hasDerivAt, innerSL_apply_apply, Real.inner_apply, mul_one]
  simpa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
    (((hasDerivAt_id' x).sub_const s).fun_pow 2).div_const 2

theorem edgeObjective (x : ℝ) : (∑ i, (x - edgeShift i)^2 / 2) = x^2 + 1 := by
  norm_num [Fin.sum_univ_two, edgeShift]
  ring

noncomputable def edgeProblem : DGD 2 ℝ where
  size := le_rfl
  W := edgeW
  symm := fun _ _ => rfl
  nonneg := by intros; norm_num [edgeW]
  row := by intro i; norm_num [Fin.sum_univ_two, edgeW]
  col := by intro j; norm_num [Fin.sum_univ_two, edgeW]
  lam := 0
  lo := by
    intro x
    rw [zero_mul, edgeForm]
    positivity
  hi := by
    intro x
    rw [edgeForm, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith only [sq_nonneg (x 0 - x 1)]
  sharpLo := by
    refine ⟨edgeShift, edgeShift_ne, ?_⟩
    rw [edgeForm]
    norm_num [edgeShift]
  beta := 0
  bnn := le_rfl
  blt := zero_lt_one
  spec := fun x => (edgeSpec x).le
  sharpSpec := ⟨edgeShift, edgeShift_ne, edgeSpec edgeShift⟩
  f := fun i x => (x - edgeShift i)^2 / 2
  g := fun i x => x - edgeShift i
  L := fun _ => 1
  Lpos := fun _ => zero_lt_one
  Lh := 1
  Lmax := by
    refine ⟨⟨0, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact le_rfl
  cvx := fun i => edgeConvex (edgeShift i)
  grad := fun i => edgeGradient (edgeShift i)
  lip := by
    intro i x y
    simp only [sub_sub_sub_cancel_right, one_mul, le_refl]
  infVal := fun _ => 0
  glb := by
    intro i
    constructor
    · rintro _ ⟨x, rfl⟩
      positivity
    · intro b hb
      exact hb ⟨edgeShift i, by simp⟩
  proj := fun _ => 0
  opt := by
    intro x y
    rw [edgeObjective, edgeObjective]
    linarith only [sq_nonneg y]
  near := by
    intro x y hy
    have h := hy 0
    rw [edgeObjective, edgeObjective] at h
    have hy0 : y = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith only [h]) (sq_nonneg _))
    rw [hy0]

-- At the allowed endpoint the two states map to one another.
noncomputable def edgeOrbit (k : ℕ) (i : Fin 2) : ℝ := if k % 2 = 0 then 0 else edgeShift i

theorem edgeRun : edgeProblem.run 1 edgeOrbit := by
  refine ⟨fun _ => ite_eq_left rfl, ?_⟩
  intro k i
  change edgeOrbit (k + 1) i = dmix edgeW (edgeOrbit k) i - (1 : ℝ) • (edgeOrbit k i - edgeShift i)
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have hnext : (k + 1) % 2 = 1 := by omega
    simp [edgeOrbit, hk, hnext, dmix]
  · have hnext : (k + 1) % 2 = 0 := by omega
    norm_num [edgeOrbit, hk, hnext, dmix, Fin.sum_univ_two, edgeShift, edgeW, smul_eq_mul]

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hstep : (1 : ℝ) ≤ (1 + edgeProblem.lam) / edgeProblem.Lh := by
    change (1 : ℝ) ≤ (1 + 0) / 1
    norm_num
  have hmin : ∀ i, ∃ z, edgeProblem.f i z = edgeProblem.infVal i := by
    intro i
    refine ⟨edgeShift i, ?_⟩
    change (edgeShift i - edgeShift i)^2 / 2 = 0
    simp
  obtain ⟨y, hy⟩ := (h 2 ℝ edgeProblem 1 zero_lt_one hstep edgeOrbit edgeRun hmin).1 0
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy (1 / 3) (by norm_num)
  have he := hN (2*N) (by omega)
  have ho := hN (2*N + 1) (by omega)
  have he' : (2*N) % 2 = 0 := by omega
  have ho' : (2*N+1) % 2 = 1 := by omega
  have h0 : dist (0 : ℝ) y < 1 / 3 := by simpa only [edgeOrbit, he', ite_true] using he
  have h1 : dist (1 : ℝ) y < 1 / 3 := by
    norm_num [edgeOrbit, ho', edgeShift] at ho
    exact ho
  have ht := dist_triangle (0 : ℝ) y 1
  rw [dist_comm y 1, dist_zero_left, norm_one] at ht
  linarith

theorem DGD.lower (P : DGD n E) (i : Fin n) (x y : E) :
    P.f i x + ⟪P.g i x, y - x⟫ ≤ P.f i y := by
  let p : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have dp : HasDerivAt p (y - x) (0 : ℝ) := AffineMap.hasDerivAt_lineMap
  have df : HasDerivAt (P.f i ∘ p) ⟪P.g i (p 0), y - x⟫ 0 :=
    (P.grad i (p 0)).comp_hasDerivAt 0 dp
  have h := ((P.cvx i).comp_affineMap p).le_slope_of_hasDerivAt
    (Set.mem_univ _) (Set.mem_univ _) zero_lt_one df
  simp [slope_def_field, p] at h
  linarith only [h]

theorem DGD.upper (P : DGD n E) (i : Fin n) (x y : E) :
    P.f i y ≤ P.f i x + ⟪P.g i x, y - x⟫ + P.L i / 2 * ‖y - x‖^2 := by
  let p : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  let q := P.L i / 2 * ‖y - x‖^2
  let r (t : ℝ) := P.f i (p t) - t * ⟪P.g i x, y - x⟫ - t^2 * q
  have dr (t : ℝ) : HasDerivAt r
      (⟪P.g i (p t), y - x⟫ - ⟪P.g i x, y - x⟫ - 2 * t * q) t := by
    have dp : HasDerivAt p (y - x) t := AffineMap.hasDerivAt_lineMap
    have df : HasDerivAt (P.f i ∘ p) ⟪P.g i (p t), y - x⟫ t :=
      (P.grad i (p t)).comp_hasDerivAt t dp
    have dsq : HasDerivAt (fun s : ℝ => s^2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    exact (df.sub (hasDerivAt_mul_const ⟪P.g i x, y - x⟫)).sub (dsq.mul_const q)
  have hr : AntitoneOn r (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (dr t).continuousAt.continuousWithinAt)
      (fun t _ => (dr t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : 0 ≤ t := interior_subset ht
    have hlen : ‖p t - x‖ = t * ‖y - x‖ := by
      rw [show p t = t • (y - x) + x from AffineMap.lineMap_apply_module' x y t,
        add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    rw [(dr t).deriv, ← inner_sub_left, sub_nonpos]
    calc
      _ ≤ ‖P.g i (p t) - P.g i x‖ * ‖y - x‖ := real_inner_le_norm _ _
      _ ≤ P.L i * ‖p t - x‖ * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (P.lip i (p t) x) (norm_nonneg _)
      _ = 2 * t * q := by rw [hlen]; unfold q; ring
  have h := hr Set.self_mem_Ici (Set.mem_Ici.mpr zero_le_one) zero_le_one
  simp [r, p, q] at h
  linarith only [h]

-- Twice the Lyapunov function in lines 554–556.
noncomputable def DGD.energy (P : DGD n E) (a : ℝ) (x : Fin n → E) : ℝ :=
  (∑ i, ‖x i‖^2) + 2 * a * (∑ i, P.f i (x i)) - dform P.W x

theorem DGD.energyForm (P : DGD n E) (x y : Fin n → E) :
    dform P.W x + 2 * (∑ i, ⟪y i - x i, dmix P.W x i⟫) +
      P.lam * (∑ i, ‖y i - x i‖^2) ≤ dform P.W y := by
  have hcross : (∑ i, ⟪x i, dmix P.W y i⟫) = ∑ i, ⟪y i, dmix P.W x i⟫ := by
    simp only [dmix, inner_sum, real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [P.symm j i, real_inner_comm]
  have hd (i : Fin n) : dmix P.W (fun j => y j - x j) i =
      dmix P.W y i - dmix P.W x i := by
    simp only [dmix, smul_sub, Finset.sum_sub_distrib]
  have hl := P.lo (fun i => y i - x i)
  simp only [dform, hd, inner_sub_left, inner_sub_right, Finset.sum_sub_distrib] at hl ⊢
  linarith only [hcross, hl]

theorem DGD.energyNode (P : DGD n E) (a : ℝ) (ha : 0 < a)
    (hs : a ≤ (1 + P.lam) / P.Lh) (i : Fin n) (u v w : E)
    (hv : v = w - a • P.g i u)
    (hu : P.f i v ≤ P.f i u + ⟪P.g i u, v - u⟫ + P.L i / 2 * ‖v - u‖^2) :
    ‖v‖^2 + 2 * a * P.f i v ≤
      ‖u‖^2 + 2 * a * P.f i u + 2 * ⟪v - u, w⟫ + P.lam * ‖v - u‖^2 := by
  have hL : a * P.L i ≤ 1 + P.lam :=
    (mul_le_mul_of_nonneg_left (P.Lle i) ha.le).trans ((le_div_iff₀ P.Lhpos).mp hs)
  have hw : w = v + a • P.g i u := sub_eq_iff_eq_add.mp hv.symm
  have hc : ⟪v - u, w⟫ = ‖v‖^2 - ⟪v, u⟫ + a * ⟪P.g i u, v - u⟫ := by
    rw [real_inner_comm, hw, inner_add_left, real_inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq]
  linarith only [hc, norm_sub_sq_real v u, mul_le_mul_of_nonneg_left hu ha.le,
    mul_le_mul_of_nonneg_right hL (sq_nonneg ‖v - u‖)]

-- Lines 602–607, including the equality case of the stepsize bound.
theorem DGD.energyStep (P : DGD n E) (a : ℝ) (x : ℕ → Fin n → E)
    (ha : 0 < a) (hs : a ≤ (1 + P.lam) / P.Lh) (hx : P.run a x)
    (hu : ∀ (i : Fin n) (u v : E),
      P.f i v ≤ P.f i u + ⟪P.g i u, v - u⟫ + P.L i / 2 * ‖v - u‖^2) (k : ℕ) :
    P.energy a (x (k+1)) ≤ P.energy a (x k) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    P.energyNode a ha hs i (x k i) (x (k+1) i) (dmix P.W (x k) i)
      (hx.2 k i) (hu i _ _)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  unfold DGD.energy
  linarith only [h, P.energyForm (x k) (x (k+1))]

-- Taking a trial gradient step needs only a lower bound, even without a minimizer.
theorem DGD.gradientGap (P : DGD n E) (i : Fin n) (u : E)
    (hu : ∀ v : E, P.f i v ≤ P.f i u + ⟪P.g i u, v - u⟫ + P.L i / 2 * ‖v - u‖^2) :
    ‖P.g i u‖^2 ≤ 2 * P.L i * (P.f i u - P.infVal i) := by
  have hL := P.Lpos i
  have h := le_trans ((P.glb i).1 ⟨_, rfl⟩) (hu (u - (P.L i)⁻¹ • P.g i u))
  rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hL)] at h
  field_simp at h
  linarith only [h]

theorem DGD.boundGrad (P : DGD n E) (a : ℝ) (x : ℕ → Fin n → E)
    (ha : 0 < a) (hs : a ≤ (1 + P.lam) / P.Lh) (hx : P.run a x)
    (hu : ∀ (i : Fin n) (u v : E),
      P.f i v ≤ P.f i u + ⟪P.g i u, v - u⟫ + P.L i / 2 * ‖v - u‖^2) (k : ℕ) :
    dnorm (P.h (x k)) ≤ P.D := by
  have he : P.energy a (x k) ≤ 2 * a * ∑ i, P.f i 0 := by
    induction k with
    | zero => simp [DGD.energy, dform, hx.1]
    | succ k ih => exact (P.energyStep a x ha hs hx hu k).trans ih
  have hf : (∑ i, P.f i (x k i)) ≤ ∑ i, P.f i 0 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * a by positivity)
    unfold DGD.energy at he
    linarith only [he, P.hi (x k)]
  apply Real.le_sqrt_of_sq_le
  rw [dnorm_sq]
  calc
    _ ≤ ∑ i, 2 * P.Lh * (P.f i (x k i) - P.infVal i) := by
      refine Finset.sum_le_sum fun i _ => (P.gradientGap i (x k i) (hu i _)).trans ?_
      have hi : P.infVal i ≤ P.f i (x k i) := (P.glb i).1 ⟨_, rfl⟩
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (P.Lle i) (by norm_num)) (sub_nonneg.mpr hi)
    _ ≤ 2 * P.Lh * ∑ i, (P.f i 0 - P.infVal i) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left (sub_le_sub hf le_rfl)
        (mul_nonneg (by norm_num) P.Lhpos.le)

theorem DGD.meanStep (P : DGD n E) (a : ℝ) (x : ℕ → Fin n → E)
    (hx : P.run a x) (k : ℕ) :
    davg (x (k+1)) = davg (x k) - a • davg (P.h (x k)) := by
  have hsum : ∑ i, dmix P.W (x k) i = ∑ j, x k j := by
    unfold dmix
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, P.col, one_smul]
  unfold davg
  simp only [hx.2 k, Finset.sum_sub_distrib, hsum, ← Finset.smul_sum, smul_sub]
  rw [smul_comm ((n : ℝ)⁻¹) a]

noncomputable def dcenter (y : Fin n → E) : Fin n → E := fun i => y i - davg y

theorem dcenter_sum (hn : 0 < (n : ℝ)) (y : Fin n → E) :
    ∑ i, dcenter y i = 0 := by
  unfold dcenter davg
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn.ne', one_smul, sub_self]

theorem dcenter_norm_le (hn : 0 < (n : ℝ)) (y : Fin n → E) :
    dnorm (dcenter y) ≤ dnorm y := by
  let u := WithLp.toLp 2 (dcenter y)
  let v := WithLp.toLp 2 (fun _ : Fin n => davg y)
  have ho : ⟪u, v⟫ = 0 := by
    change ∑ i, ⟪dcenter y i, davg y⟫ = 0
    rw [← sum_inner, dcenter_sum hn, inner_zero_left]
  have he : u + v = WithLp.toLp 2 y := by
    change (WithLp.toLp 2 y - v) + v = _
    exact sub_add_cancel _ _
  change ‖u‖ ≤ ‖WithLp.toLp 2 y‖
  rw [← he]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real, ho, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem DGD.mixCentered (P : DGD n E) (y : Fin n → E) (i : Fin n) :
    dmix P.W (dcenter y) i = dmix P.W y i - davg y := by
  unfold dmix dcenter
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, P.row, one_smul]

theorem DGD.deviation (P : DGD n E) (a : ℝ) (x : ℕ → Fin n → E)
    (ha : 0 < a) (hx : P.run a x) (hb : ∀ k, dnorm (P.h (x k)) ≤ P.D)
    (k : ℕ) (i : Fin n) : ‖x k i - davg (x k)‖ ≤ a * P.D / (1 - P.beta) := by
  have hd : 0 < 1 - P.beta := sub_pos.mpr P.blt
  suffices hs : dnorm (dcenter (x k)) ≤ a * P.D / (1 - P.beta) from
    (PiLp.norm_apply_le (WithLp.toLp 2 (dcenter (x k))) i).trans hs
  induction k with
  | zero =>
    have h0 : dcenter (x 0) = 0 := by
      funext j
      simp [dcenter, davg, hx.1]
    rw [h0, dnorm, WithLp.toLp_zero, norm_zero]
    exact div_nonneg (mul_nonneg ha.le P.Dnn) hd.le
  | succ k ih =>
    let y := dmix P.W (dcenter (x k))
    let g := dcenter (P.h (x k))
    have hy : dnorm y ≤ P.beta * dnorm (dcenter (x k)) := by
      have hz : davg (dcenter (x k)) = 0 := by
        rw [davg, dcenter_sum P.npos, smul_zero]
      simpa only [hz, sub_zero] using P.spec (dcenter (x k))
    have hg : dnorm g ≤ P.D := (dcenter_norm_le P.npos _).trans (hb k)
    have he : dcenter (x (k+1)) = y - a • g := by
      funext j
      change x (k+1) j - davg (x (k+1)) =
        dmix P.W (dcenter (x k)) j - a • (P.h (x k) j - davg (P.h (x k)))
      rw [hx.2 k j, P.meanStep a x hx k, P.mixCentered, smul_sub]
      exact sub_sub_sub_comm _ _ _ _
    rw [he]
    calc
      dnorm (y - a • g) ≤ dnorm y + a * dnorm g := by
        unfold dnorm
        rw [WithLp.toLp_sub, WithLp.toLp_smul]
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ha] using
          norm_sub_le (WithLp.toLp 2 y) (a • WithLp.toLp 2 g)
      _ ≤ P.beta * (a * P.D / (1 - P.beta)) + a * P.D :=
        add_le_add (hy.trans (mul_le_mul_of_nonneg_left ih P.bnn))
          (mul_le_mul_of_nonneg_left hg ha.le)
      _ = a * P.D / (1 - P.beta) := by
        field_simp
        ring

-- Take one descent step after subtracting an affine lower bound.
theorem dgd_support_gap (F : E → ℝ) (G : E → E) (T : ℝ) (hT : 0 < T)
    (hup : ∀ u v, F v ≤ F u + ⟪G u, v - u⟫ + T / 2 * ‖v - u‖^2)
    (u p : E) (b : ℝ) (hs : ∀ v, b + ⟪p, v - u⟫ ≤ F v) :
    ‖G u - p‖^2 ≤ 2 * T * (F u - b) := by
  let d := T⁻¹ • (G u - p)
  have hd : T • d = G u - p := smul_inv_smul₀ hT.ne' _
  have hstep := (hs (u - d)).trans (hup u (u - d))
  rw [sub_right_comm u d u, sub_self, zero_sub, inner_neg_right, inner_neg_right,
    norm_neg] at hstep
  have hip : ⟪G u, d⟫ - ⟪p, d⟫ = T * ‖d‖^2 := by
    rw [← inner_sub_left, ← hd, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hq : T * ‖d‖^2 ≤ 2 * (F u - b) := by linarith only [hstep, hip]
  rw [← hd, norm_smul, Real.norm_eq_abs, abs_of_pos hT]
  linarith only [mul_le_mul_of_nonneg_left hq hT.le]

theorem DGD.coco (P : DGD n E)
    (hl : ∀ (i : Fin n) (u v : E), P.f i u + ⟪P.g i u, v - u⟫ ≤ P.f i v)
    (hu : ∀ (i : Fin n) (u v : E),
      P.f i v ≤ P.f i u + ⟪P.g i u, v - u⟫ + P.L i / 2 * ‖v - u‖^2)
    (x : E) : P.G (P.proj x) = 0 ∧ ‖P.gbar x‖^2 ≤ P.Lbar * ⟪P.gbar x, x - P.proj x⟫ := by
  let F := fun y => ∑ i, P.f i y
  let T := ∑ i, P.L i
  let z := P.proj x
  have hT : 0 < T := by
    have : NeZero n := ⟨(lt_of_lt_of_le (by decide : 0 < 2) P.size).ne'⟩
    exact Finset.sum_pos (fun i _ => P.Lpos i) Finset.univ_nonempty
  have hlow (u v : E) : F u + ⟪P.G u, v - u⟫ ≤ F v := by
    unfold F DGD.G
    rw [sum_inner, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hl i u v
  have hup (u v : E) : F v ≤ F u + ⟪P.G u, v - u⟫ + T / 2 * ‖v - u‖^2 := by
    unfold F DGD.G T
    rw [sum_inner, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hu i u v
  have hmin (u : E) : ‖P.G u‖^2 ≤ 2 * T * (F u - F z) := by
    have hs (v : E) : F z + ⟪(0 : E), v - u⟫ ≤ F v := by
      rw [inner_zero_left, add_zero]
      exact P.opt x v
    simpa only [sub_zero] using dgd_support_gap F P.G T hT hup u 0 (F z) hs
  have hz : P.G z = 0 := by
    by_contra hn
    linarith only [hmin z, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)]
  refine ⟨hz, ?_⟩
  have hs (v : E) : F x + ⟪P.G x, z - x⟫ + ⟪P.G x, v - z⟫ ≤ F v := by
    rw [add_assoc, ← inner_add_right, show z - x + (v - z) = v - x by module]
    exact hlow x v
  have hr := dgd_support_gap F P.G T hT hup z (P.G x) _ hs
  rw [hz, zero_sub, norm_neg, ← neg_sub x z, inner_neg_right] at hr
  have htotal : ‖P.G x‖^2 ≤ T * ⟪P.G x, x - z⟫ := by linarith only [hmin x, hr]
  unfold DGD.gbar DGD.Lbar
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr P.npos), real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left htotal (sq_nonneg ((n : ℝ)⁻¹))]

theorem DGD.boundMean (P : DGD n E) (x y : Fin n → E) (r : ℝ)
    (h : ∀ i, ‖x i - y i‖ ≤ r) :
    ‖davg (P.h x) - davg (P.h y)‖ ≤ P.Lbar * r := by
  have hn := (inv_pos.mpr P.npos).le
  unfold davg DGD.h DGD.Lbar
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg hn,
    mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => (P.lip i _ _).trans
      (mul_le_mul_of_nonneg_left (h i) (P.Lpos i).le))) hn

theorem DGD.gradError (P : DGD n E) (a : ℝ) (x : Fin n → E) (ha : 0 < a)
    (hb : ∀ i, ‖x i - davg x‖ ≤ a * P.D / (1-P.beta)) :
    ‖P.gbar (davg x) - davg (P.h x)‖ ≤ a * P.D * P.Lh / (1-P.beta) := by
  have hl : P.Lbar ≤ P.Lh := by
    rw [DGD.Lbar, inv_mul_le_iff₀ P.npos]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => P.Lle i)
  have hr := div_nonneg (mul_nonneg ha.le P.Dnn) (sub_pos.mpr P.blt).le
  calc
    _ ≤ P.Lbar * (a * P.D / (1-P.beta)) :=
      P.boundMean (fun _ => davg x) x _ (fun i => (norm_sub_rev _ _).le.trans (hb i))
    _ ≤ P.Lh * (a * P.D / (1-P.beta)) := mul_le_mul_of_nonneg_right hl hr
    _ = _ := by ring

-- The coefficients printed in Lemma 3 permit a simpler contraction proof:
-- one copy of the gradient pairing controls the squared gradient,
-- the other controls the squared distance to the nearest solution.
theorem DGD.curveFacts (P : DGD n E) (a c₁ c₂ : ℝ)
    (hc : P.curve c₁ c₂) (ha : 0 < a) (hs : a ≤ c₁)
    (hz : ∀ x, P.G (P.proj x) = 0) :
    a * P.Lbar ≤ 1 ∧ ∃ b : ℝ, c₂ < b ∧
      ∀ x, b * ‖x - P.proj x‖^2 ≤ ⟪P.gbar x, x - P.proj x⟫ := by
  have hn := P.npos
  have hL := P.Lbpos
  have scale (s : ℝ) (x : E)
      (h : s * ‖x-P.proj x‖^2 ≤ ⟪P.G x - P.G (P.proj x), x-P.proj x⟫) :
      (s / n) * ‖x-P.proj x‖^2 ≤ ⟪P.gbar x, x-P.proj x⟫ := by
    rw [hz, sub_zero] at h
    rw [DGD.gbar, real_inner_smul_left, div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (inv_pos.mpr hn).le
  rcases hc with ⟨m, hm, hmono, rfl, rfl⟩ | ⟨v, θ, hv, _, hθ, hres, rfl, rfl⟩
  · have hm' := div_pos hm hn
    have hp := add_pos hm' hL
    refine ⟨?_, m / n, ?_, fun x => scale m x (hmono x (P.proj x))⟩
    · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm'.le) ha.le).trans
        ((le_div_iff₀ hp).mp hs)
    · rw [div_lt_iff₀ hp]
      linarith only [mul_pos hm' hm']
  · have ht := (le_div_iff₀ hL).mp hs
    refine ⟨ht.trans hθ, v / n, ?_, fun x => scale v x (hres x)⟩
    exact mul_lt_of_lt_one_left (div_pos hv hn) (sub_lt_self _ ((mul_pos ha hL).trans_le ht))

-- The step restriction implies a*c₂ < 1 whenever some point is not optimal.
theorem DGD.rateGuard (P : DGD n E) (a c₁ c₂ : ℝ)
    (hc : P.curve c₁ c₂) (ha : 0 < a) (hs : a ≤ c₁)
    (hz : ∀ x, P.G (P.proj x) = 0) :
    a * c₂ < 1 ∨ ∀ y, y = P.proj y := by
  obtain ⟨hal, b, hb, hmon⟩ := P.curveFacts a c₁ c₂ hc ha hs hz
  by_cases h : ∀ y, y = P.proj y
  · exact Or.inr h
  obtain ⟨y, hy⟩ := not_forall.mp h
  have hnorm : 0 < ‖y - P.proj y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hlip : ‖P.gbar y - P.gbar (P.proj y)‖ ≤ P.Lbar * ‖y - P.proj y‖ :=
    P.boundMean (fun _ => y) (fun _ => P.proj y) _ (fun _ => le_rfl)
  rw [show P.gbar (P.proj y) = 0 by rw [DGD.gbar, hz, smul_zero], sub_zero] at hlip
  have hle : b ≤ P.Lbar := by
    apply (mul_le_mul_iff_of_pos_right (pow_pos hnorm 2)).mp
    calc
      _ ≤ ⟪P.gbar y, y - P.proj y⟫ := hmon y
      _ ≤ ‖P.gbar y‖ * ‖y - P.proj y‖ := real_inner_le_norm _ _
      _ ≤ P.Lbar * ‖y - P.proj y‖ * ‖y - P.proj y‖ :=
        mul_le_mul_of_nonneg_right hlip hnorm.le
      _ = _ := by ring
  exact Or.inl ((mul_lt_mul_of_pos_left (hb.trans_le hle) ha).trans_le hal)

theorem DGD.single (P : DGD n E) (a c δ : ℝ) (u v g : E)
    (ha : 0 < a) (hd : 0 < δ) (haL : a * P.Lbar ≤ 1)
    (hx : v = u - a • g)
    (hg : ‖P.gbar u - g‖ ≤ a * P.D * P.Lh / (1-P.beta))
    (hc : c * ‖u - P.proj u‖^2 ≤ ⟪P.gbar u, u - P.proj u⟫)
    (hco : ‖P.gbar u‖^2 ≤ P.Lbar * ⟪P.gbar u, u - P.proj u⟫) :
    ‖v - P.proj v‖^2 ≤ dC3sq a c δ * ‖u - P.proj u‖^2 + P.C4sq a δ := by
  have hpert (x y : E) : ‖x + a • y‖^2 ≤
      (1 + a * δ) * ‖x‖^2 + a * (a + δ⁻¹) * ‖y‖^2 := by
    have hy : 2 * ‖x‖ * ‖y‖ ≤ δ * ‖x‖^2 + δ⁻¹ * ‖y‖^2 := by
      apply (mul_le_mul_iff_of_pos_left hd).mp
      rw [mul_add, mul_inv_cancel_left₀ hd.ne']
      linarith only [sq_nonneg (δ * ‖x‖ - ‖y‖)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x (a • y)) 2).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    linarith only [mul_le_mul_of_nonneg_left hy ha.le]
  have hi : 0 ≤ ⟪P.gbar u, u - P.proj u⟫ :=
    (mul_nonneg_iff_of_pos_left P.Lbpos).mp ((sq_nonneg _).trans hco)
  have hcap : a * ‖P.gbar u‖^2 ≤ ⟪P.gbar u, u - P.proj u⟫ := by
    refine (mul_le_mul_of_nonneg_left hco ha.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hi haL
  have hgrad : ‖u - P.proj u - a • P.gbar u‖^2 ≤ (1 - a*c) * ‖u - P.proj u‖^2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (P.gbar u),
      norm_smul, Real.norm_of_nonneg ha.le]
    linarith only [mul_le_mul_of_nonneg_left hcap ha.le, mul_le_mul_of_nonneg_left hc ha.le]
  have heq : v - P.proj u = (u - P.proj u - a • P.gbar u) + a • (P.gbar u - g) := by
    rw [hx, smul_sub]
    abel
  calc
    ‖v - P.proj v‖^2 ≤ ‖v - P.proj u‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (P.near v _ (P.opt u)) 2
    _ ≤ (1 + a * δ) * ‖u - P.proj u - a • P.gbar u‖^2 +
        a * (a + δ⁻¹) * ‖P.gbar u - g‖^2 := by
      rw [heq]
      exact hpert _ _
    _ ≤ (1 + a * δ) * ((1 - a*c) * ‖u - P.proj u‖^2) +
        a * (a + δ⁻¹) * (a * P.D * P.Lh / (1-P.beta))^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hgrad (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg 2) (by positivity))
    _ = dC3sq a c δ * ‖u - P.proj u‖^2 + P.C4sq a δ := by
      rw [dC3sq, DGD.C4sq, div_pow]
      ring

theorem dGeom (e : ℕ → ℝ) (q t : ℝ) (hq : 0 ≤ q) (hlt : q < 1)
    (ht : 0 ≤ t) (hn : ∀ k, 0 ≤ e k)
    (hs : ∀ k, e (k+1)^2 ≤ q * e k ^ 2 + t) (k : ℕ) :
    e k ≤ (Real.sqrt q)^k * e 0 + Real.sqrt t / Real.sqrt (1-q) := by
  have hgap := sub_pos.mpr hlt
  have bound : e k ^ 2 ≤ ((Real.sqrt q)^k * e 0)^2 +
      (Real.sqrt t / Real.sqrt (1-q))^2 := by
    rw [div_pow, Real.sq_sqrt ht, Real.sq_sqrt hgap.le]
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      exact le_add_of_nonneg_right (div_nonneg ht hgap.le)
    | succ k ih =>
      calc
        e (k+1)^2 ≤ q * e k ^ 2 + t := hs k
        _ ≤ q * (((Real.sqrt q)^k * e 0)^2 + t / (1-q)) + t :=
          add_le_add (mul_le_mul_of_nonneg_left ih hq) le_rfl
        _ = ((Real.sqrt q)^(k+1) * e 0)^2 + t / (1-q) := by
          rw [pow_succ' (Real.sqrt q) k, mul_assoc (Real.sqrt q),
            mul_pow (Real.sqrt q), Real.sq_sqrt hq]
          linarith only [div_mul_cancel₀ t hgap.ne']
  have hfirst := mul_nonneg (pow_nonneg (Real.sqrt_nonneg q) k) (hn 0)
  have hlast := div_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg (1-q))
  rw [← Real.sqrt_sq (hn k)]
  apply (Real.sqrt_le_left (add_nonneg hfirst hlast)).mpr
  linarith only [bound, mul_nonneg hfirst hlast]

theorem DGD.special (P : DGD n E) (a c δ : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hac : a*c < 1) (hd : δ = c / (2*(1-a*c))) :
    0 < δ ∧ dC3sq a c δ = 1 - a*c/2 ∧
    0 < Real.sqrt (dC3sq a c δ) ∧ Real.sqrt (dC3sq a c δ) < 1 ∧
    Real.sqrt (P.C4sq a δ) / Real.sqrt (1-dC3sq a c δ) ≤
      (2 * P.Lh * P.D / c) * (a / (1-P.beta)) := by
  have hgap := sub_pos.mpr hac
  have hδ : 0 < δ := by rw [hd]; positivity
  have hq : dC3sq a c δ = 1 - a*c/2 := by
    unfold dC3sq
    rw [hd]
    field_simp
    ring
  refine ⟨hδ, hq, Real.sqrt_pos.mpr ?_, (Real.sqrt_lt' zero_lt_one).mpr ?_, ?_⟩
  · linarith only [hq, hac]
  · linarith only [hq, mul_pos ha hc]
  have hβ := sub_pos.mpr P.blt
  have hL := P.Lhpos
  have hD := P.Dnn
  have hsum : a + δ⁻¹ ≤ 2 / c := by
    rw [hd, inv_div]
    field_simp
    linarith only [mul_pos ha hc]
  rw [hq, sub_sub_cancel, ← Real.sqrt_div' _ (show 0 ≤ a*c/2 by positivity)]
  apply (Real.sqrt_le_left (by positivity)).mpr
  calc
    P.C4sq a δ / (a*c/2) ≤ a^3 * (2/c) * (P.Lh^2 * P.D^2) / (1-P.beta)^2 / (a*c/2) := by
      unfold DGD.C4sq
      gcongr
    _ = _ := by field_simp

-- Consequence of the hypotheses alone: any failure of the special step guard
-- forces every point to be a global minimizer, hence the mean error is zero.
theorem DGD.rateCase (P : DGD n E) (a c₁ c₂ : ℝ)
    (hc : P.curve c₁ c₂) (ha : 0 < a) (hs : a ≤ c₁) :
    a * c₂ < 1 ∨ (∀ x, P.err x = 0) := by
  rcases P.rateGuard a c₁ c₂ hc ha hs (fun t => (P.coco P.lower P.upper t).1) with h | h
  · exact Or.inl h
  · exact Or.inr fun x => by rw [DGD.err, ← h (davg x), sub_self, norm_zero]

theorem DGD.recurrence (P : DGD n E) (a c₁ c₂ : ℝ)
    (hc : P.curve c₁ c₂) (ha : 0 < a) (hs : a ≤ min ((1 + P.lam) / P.Lh) c₁)
    (x : ℕ → Fin n → E) (hx : P.run a x) (δ : ℝ) (hd : 0 < δ) (k : ℕ) :
    P.err (x (k+1)) ^ 2 ≤ dC3sq a c₂ δ * P.err (x k) ^ 2 + P.C4sq a δ := by
  obtain ⟨h1, h2⟩ := le_min_iff.mp hs
  have hdev := P.deviation a x ha hx (P.boundGrad a x ha h1 hx P.upper) k
  have hco := P.coco P.lower P.upper
  obtain ⟨hal, b, hb, hmon⟩ := P.curveFacts a c₁ c₂ hc ha h2 (fun u => (hco u).1)
  let u := davg (x k)
  exact P.single a c₂ δ u (davg (x (k+1))) (davg (P.h (x k))) ha hd hal
    (P.meanStep a x hx k) (P.gradError a (x k) ha hdev)
    ((mul_le_mul_of_nonneg_right hb.le (sq_nonneg _)).trans (hmon u)) (hco u).2

theorem DGD.iterate (P : DGD n E) (a δ c : ℝ) (ha : 0 < a) (hd : 0 < δ)
    (x : ℕ → Fin n → E)
    (hs : ∀ k, P.err (x (k+1)) ^ 2 ≤ dC3sq a c δ * P.err (x k) ^ 2 + P.C4sq a δ)
    (hq : 0 ≤ dC3sq a c δ) (hlt : dC3sq a c δ < 1) (k : ℕ) :
    P.err (x k) ≤ Real.sqrt (dC3sq a c δ) ^ k * P.err (x 0) +
      Real.sqrt (P.C4sq a δ) / Real.sqrt (1 - dC3sq a c δ) :=
  dGeom (fun j => P.err (x j)) _ _ hq hlt (by unfold DGD.C4sq; positivity)
    (fun _ => norm_nonneg _) hs k

theorem prove_claim_2 : claim_2 := by
  intro n E _ _ _ _ P a c₁ c₂ hc ha hs x hx
  have hrec := P.recurrence a c₁ c₂ hc ha hs x hx
  refine ⟨hrec, ?_⟩
  intro hp hac
  let δ := c₂ / (2 * (1-a*c₂))
  obtain ⟨hd, hq, hr, hlt, herr⟩ := P.special a c₂ δ ha hp hac rfl
  refine ⟨hd, hq, hr, hlt, ?_⟩
  intro k
  have h0 : 0 ≤ dC3sq a c₂ δ := by linarith only [hq, hac]
  have h1 : dC3sq a c₂ δ < 1 := by linarith only [hq, mul_pos ha hp]
  exact (P.iterate a δ c₂ ha hd x (hrec δ hd) h0 h1 k).trans (add_le_add le_rfl herr)

theorem prove_claim_3 : claim_3 := by
  intro n E _ _ _ _ P a c₁ c₂ hc ha hs x hx δ hd hq hlt k i
  have hrec := (prove_claim_2 n E P a c₁ c₂ hc ha hs.le x hx).1 δ hd
  have hmean := P.iterate a δ c₂ ha hd x hrec hq hlt k
  have hstart : P.err (x 0) = ‖P.proj (davg (x 0))‖ := by
    have h0 : davg (x 0) = 0 := by simp [davg, hx.1]
    rw [DGD.err, h0, zero_sub, norm_neg]
  rw [hstart] at hmean
  have hgrad := P.boundGrad a x ha (le_min_iff.mp hs.le).1 hx P.upper
  have hdev := P.deviation a x ha hx hgrad k i
  calc
    _ ≤ ‖x k i - davg (x k)‖ + ‖davg (x k) - P.proj (davg (x k))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [add_comm]; exact add_le_add hmean hdev

abbrev DStack (m : ℕ) (U : Type) := PiLp 2 (fun _ : Fin m => U)

noncomputable def DGD.obj (P : DGD n E) (u : E) : ℝ := (n : ℝ)⁻¹ * ∑ i, P.f i u

noncomputable def DGD.res (P : DGD n E) (u : E) : ℝ := P.obj u - P.obj (P.proj 0)

noncomputable def DGD.noise (P : DGD n E) (a : ℝ) : ℝ := a * P.D * P.Lh / (1-P.beta)

noncomputable def dPaperC (w : Fin n → E) (z : E) : ℝ :=
  (dnorm w + dnorm (fun i => w i - z)) / Real.sqrt n

noncomputable def DGD.stackG (P : DGD n E) (a : ℝ) (u : DStack n E) : DStack n E :=
  WithLp.toLp 2 (fun i => u i - dmix P.W (fun j => u j) i + a • P.g i (u i))

def dDrop (a C r s : ℝ) : Prop := 0 < C ∧ s ≤ r - a * r^2 / (4*C^2)

def dWhile (a C b : ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (∀ j : ℕ, j < k → C * Real.sqrt 2 * b < r j) →
    (0 < k → r k ≤ 4*C^2 / (a*k)) ∧
    (C * Real.sqrt 2 * b < r k → dDrop a C (r k) (r (k+1)))

def dAbove (a C b : ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, C * Real.sqrt 2 * b < r k →
    dDrop a C (r k) (r (k+1)) ∧ (0 < k → r k ≤ 4*C^2 / (a*k))

noncomputable def DGD.stackF (P : DGD n E) (a : ℝ) (u : DStack n E) : ℝ :=
  P.energy a (fun i => u i) / 2

-- [REPAIR] Lines 867-873 mean until the first visit at or below the threshold. Include that arrival in the rate for k ≥ 1. Show the explicit drop a r²/(4C²), forcing C > 0 when active.
-- [REPAIR] Lines 876-891 use a Lyapunov minimizer whose existence is not assumed in 428-435. For every C ≥ ‖Proj(0)‖ prove the stopped bounds unconditionally, with a uniform choice C = ‖Proj(0)‖.
-- [REPAIR] L887-891. For every optimal z we also prove ‖P.proj 0‖ ≤ dPaperC w z for every stacked w, even if w does not minimize ξ. Only the pointwise rate fixes w to be a minimizer.
-- [REPAIR] For the exact C from 887-891 prove in addition the bounds whenever above threshold, for every choice of both minimizers. The possibly step-dependent C is not needed for uniformity in the step.
-- [REPAIR] Lines 577-579, 644, 867-868 keep zero initialization and positive fixed step. As in Theorem 3 use local infima in D, agreeing with the minima whenever attained.
def claim_4 : Prop :=
  ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (P : DGD n E) (a : ℝ),
    0 < a → a ≤ min ((1 + P.lam) / P.Lh) (1 / P.Lbar) →
    ∀ x, P.run a x →
    let r := fun k => P.res (davg (x k))
    (∀ C : ℝ, ‖P.proj 0‖ ≤ C → dWhile a C (P.noise a) r) ∧
    (∀ (w : Fin n → E) (z : E), (∀ y, P.obj z ≤ P.obj y) →
      ‖P.proj 0‖ ≤ dPaperC w z ∧
      ((∀ v, P.stackF a (WithLp.toLp 2 w) ≤ P.stackF a v) →
        dAbove a (dPaperC w z) (P.noise a) r))

theorem DGD.objOpt (P : DGD n E) (u y : E) : P.obj (P.proj u) ≤ P.obj y :=
  mul_le_mul_of_nonneg_left (P.opt u y) (inv_pos.mpr P.npos).le

theorem DGD.resNN (P : DGD n E) (u : E) : 0 ≤ P.res u :=
  sub_nonneg.mpr (P.objOpt 0 u)

theorem DGD.resLow (P : DGD n E) (u v : E) :
    P.res u + ⟪P.gbar u, v-u⟫ ≤ P.res v := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => P.lower i u v)
  rw [Finset.sum_add_distrib, ← sum_inner] at hs
  unfold DGD.res DGD.obj DGD.gbar DGD.G
  rw [real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left hs (inv_pos.mpr P.npos).le]

theorem DGD.resHigh (P : DGD n E) (u v : E) :
    P.res v ≤ P.res u + ⟪P.gbar u, v-u⟫ + P.Lbar / 2 * ‖v-u‖^2 := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => P.upper i u v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← sum_inner,
    ← Finset.sum_mul, ← Finset.sum_div] at hs
  unfold DGD.res DGD.obj DGD.gbar DGD.G DGD.Lbar
  rw [real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left hs (inv_pos.mpr P.npos).le]

theorem DGD.resMin (P : DGD n E) (z : E) (hz : ∀ y, P.obj z ≤ P.obj y) :
    P.res z = 0 ∧ P.gbar z = 0 := by
  have he : P.res z = 0 := sub_eq_zero.mpr (le_antisymm (hz _) (P.objOpt 0 z))
  refine ⟨he, ?_⟩
  have hg := dgd_support_gap P.res P.gbar P.Lbar P.Lbpos P.resHigh z 0 0
    (by intro v; simpa using P.resNN v)
  rw [he, sub_self, mul_zero, sub_zero] at hg
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hg (sq_nonneg _)))

theorem DGD.resBounds (P : DGD n E) (z : E) (hz : ∀ y, P.obj z ≤ P.obj y) (u : E) :
    0 ≤ P.res u ∧ P.res u ≤ ‖P.gbar u‖ * ‖u-z‖ ∧ P.res u ≤ P.Lbar / 2 * ‖u-z‖^2 := by
  obtain ⟨hz0, hgz⟩ := P.resMin z hz
  refine ⟨P.resNN u, ?_, ?_⟩
  · have h := P.resLow u z
    rw [hz0, ← neg_sub u z, inner_neg_right] at h
    linarith only [h, real_inner_le_norm (P.gbar u) (u-z)]
  · have h := P.resHigh z u
    rw [hz0, hgz, inner_zero_left, zero_add, zero_add] at h
    exact h

theorem DGD.resStep (P : DGD n E) (a b : ℝ) (z u v g : E)
    (ha : 0 < a) (hal : a * P.Lbar ≤ 1) (hz : ∀ y, P.obj z ≤ P.obj y)
    (hv : v = u - a • g) (hg : ‖P.gbar u - g‖ ≤ b) :
    (P.res v ≤ P.res u - a/2 * ‖P.gbar u‖^2 + a/2 * b^2) ∧
    (‖v-z‖^2 + 2*a*P.res v ≤ ‖u-z‖^2 + 2*a*b*‖v-z‖) := by
  have hs := P.resHigh u v
  rw [show v - u = -(a • g) by rw [hv, sub_right_comm, sub_self, zero_sub],
    inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos ha] at hs
  have hd : P.res v ≤ P.res u - a * ⟪P.gbar u, g⟫ + a/2 * ‖g‖^2 := by
    linarith only [hs, mul_le_mul_of_nonneg_right hal (mul_nonneg ha.le (sq_nonneg ‖g‖))]
  constructor
  · have he := pow_le_pow_left₀ (norm_nonneg _) hg 2
    rw [norm_sub_sq_real] at he
    linarith only [hd, mul_le_mul_of_nonneg_left he ha.le]
  · have hl := P.resLow u z
    rw [(P.resMin z hz).1, ← neg_sub u z, inner_neg_right] at hl
    have hr : P.res v ≤ ⟪P.gbar u, v-z⟫ + a/2 * ‖g‖^2 := by
      rw [show v - z = u - z - a • g by rw [hv, sub_right_comm],
        inner_sub_right, real_inner_smul_right]
      linarith only [hd, hl]
    have he : ⟪P.gbar u - g, v-z⟫ ≤ b * ‖v-z‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
    rw [inner_sub_left] at he
    have hdist : ‖u-z‖^2 = ‖v-z‖^2 + 2*a*⟪g, v-z⟫ + a^2 * ‖g‖^2 := by
      rw [show u - z = a • g + (v - z) by rw [hv]; module,
        norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      ring
    linarith only [hdist, mul_le_mul_of_nonneg_left hr ha.le, mul_le_mul_of_nonneg_left he ha.le]

theorem dRetain {a C b d s : ℝ} (ha : 0 < a) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hab : a*b ≤ C) (h : d^2 + 2*a*s ≤ C^2 + 2*a*b*d)
    (hs : C * Real.sqrt 2 * b < s) : d ≤ C := by
  have hsb : C*b < s :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hc Real.one_lt_sqrt_two.le) hb) hs
  by_contra! hcd
  have hdiff := sub_nonneg.mpr hcd.le
  linarith only [h, mul_lt_mul_of_pos_left hsb ha,
    mul_le_mul_of_nonneg_right hab hdiff, mul_le_mul hcd.le le_rfl hdiff hd]

theorem dDecrease {a C b r s g : ℝ} (ha : 0 < a) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (h : C * Real.sqrt 2 * b < r) (hg : r ≤ g*C)
    (hs : s ≤ r - a/2*g^2 + a/2*b^2) : dDrop a C r s := by
  have ht : 0 ≤ C * Real.sqrt 2 * b := by positivity
  have hr := ht.trans_lt h
  have hC : 0 < C := by
    apply lt_of_le_of_ne hc
    intro he
    rw [← he, mul_zero] at hg
    exact hr.not_ge hg
  have hlow := pow_le_pow_left₀ ht h.le 2
  have hhigh := pow_le_pow_left₀ hr.le hg 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hlow
  rw [mul_pow] at hhigh
  refine ⟨hC, ?_⟩
  rw [le_sub_comm, div_le_iff₀ (by positivity : (0:ℝ) < 4*C^2)]
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg C),
    mul_le_mul_of_nonneg_left hlow ha.le, mul_le_mul_of_nonneg_left hhigh ha.le]

theorem dNoReturn {a C b r s g : ℝ} (ha : 0 < a) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (h : C * Real.sqrt 2 * b < s) (hu : a*s ≤ C^2 / 2) (hg : r ≤ g*C)
    (hs : s ≤ r - a/2*g^2 + a/2*b^2) : C * Real.sqrt 2 * b < r := by
  rcases le_or_gt r (C*b) with hr | hr
  · have hroot : (5:ℝ)/4 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hmid := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hroot hc) hb) h
    have hsb : C*b < s := by linarith only [hmid, mul_nonneg hc hb]
    have hab : a*b < C/2 := by
      apply lt_of_mul_lt_mul_left _ hc
      linarith only [hu, mul_lt_mul_of_pos_left hsb ha]
    linarith only [hmid, hr, hs, mul_nonneg ha.le (sq_nonneg g),
      mul_le_mul_of_nonneg_right hab.le hb]
  · have hbg : b < g := by
      apply lt_of_mul_lt_mul_right _ hc
      linarith only [hr, hg]
    have hsq := pow_le_pow_left₀ hb hbg.le 2
    exact h.trans_le (by linarith only [hs, mul_le_mul_of_nonneg_left hsq ha.le])

theorem dUntil {a C b : ℝ} {r : ℕ → ℝ} (ha : 0 < a) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hr : ∀ k, 0 ≤ r k)
    (hd : ∀ k : ℕ, (∀ j : ℕ, j ≤ k → C * Real.sqrt 2 * b < r j) →
      dDrop a C (r k) (r (k+1))) : dWhile a C b r := by
  -- Carry the reciprocal estimate in product form, including a possible zero at first entry.
  have ht : 0 ≤ C * Real.sqrt 2 * b := by positivity
  have hrate : ∀ k : ℕ, (∀ j : ℕ, j < k → C * Real.sqrt 2 * b < r j) →
      a * k * r k ≤ 4 * C ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.cast_zero, mul_zero, zero_mul]
      positivity
    | succ k ih =>
      intro h
      have high : ∀ j : ℕ, j ≤ k → C * Real.sqrt 2 * b < r j :=
        fun j hj => h j (Nat.lt_succ_of_le hj)
      have hk := ht.trans_lt (high k le_rfl)
      obtain ⟨hC, hs⟩ := hd k high
      have hden : 0 < 4 * C ^ 2 := by positivity
      have hdrop : a * r k ^ 2 ≤ (r k - r (k+1)) * (4 * C ^ 2) :=
        (div_le_iff₀ hden).mp (le_sub_comm.mp hs)
      have hdec : r (k+1) ≤ r k := hs.trans (sub_le_self _ (by positivity))
      have hprev := ih (fun j hj => high j hj.le)
      apply le_of_mul_le_mul_right _ hk
      calc
        _ = a * k * r k * r (k+1) + a * r k * r (k+1) := by rw [Nat.cast_succ]; ring
        _ ≤ 4 * C ^ 2 * r (k+1) + a * r k * r k :=
          add_le_add (mul_le_mul_of_nonneg_right hprev (hr (k+1)))
            (mul_le_mul_of_nonneg_left hdec (mul_pos ha hk).le)
        _ = 4 * C ^ 2 * r (k+1) + a * r k ^ 2 := by ring
        _ ≤ 4 * C ^ 2 * r (k+1) + (r k - r (k+1)) * (4 * C ^ 2) :=
          add_le_add le_rfl hdrop
        _ = _ := by ring
  intro k h
  constructor
  · intro hk
    apply (le_div_iff₀ (mul_pos ha (Nat.cast_pos.mpr hk))).mpr
    rw [mul_comm]
    exact hrate k h
  · intro hk
    apply hd k
    intro j hj
    rcases hj.lt_or_eq with hj | rfl
    · exact h j hj
    · exact hk

theorem dAllAbove {a C b : ℝ} {r : ℕ → ℝ} (ha : 0 < a) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hr : ∀ k, 0 ≤ r k)
    (hd : ∀ k : ℕ, C * Real.sqrt 2 * b < r k → dDrop a C (r k) (r (k+1)))
    (hback : ∀ k, C * Real.sqrt 2 * b < r (k+1) → C * Real.sqrt 2 * b < r k) :
    dAbove a C b r := by
  have hw := dUntil ha hc hb hr (fun k h => hd k (h k le_rfl))
  intro k hk
  refine ⟨hd k hk, (hw k ?_).1⟩
  intro j hj
  exact Nat.decreasingInduction (motive := fun i _ => C * Real.sqrt 2 * b < r i)
    (fun i _ => hback i) hk hj.le

-- Symmetry makes the mixed terms in the expansion of the quadratic form equal.
theorem DGD.stackFormExpansion (P : DGD n E) (x y : Fin n → E) :
    dform P.W y = dform P.W x + 2 * (∑ i, ⟪dmix P.W x i, y i - x i⟫) +
      dform P.W (fun i => y i - x i) := by
  have hcross : (∑ i, ⟪x i, dmix P.W y i⟫) = ∑ i, ⟪y i, dmix P.W x i⟫ := by
    simp only [dmix, inner_sum, real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [P.symm j i, real_inner_comm]
  have hd (i : Fin n) : dmix P.W (fun j => y j - x j) i =
      dmix P.W y i - dmix P.W x i := by
    simp only [dmix, smul_sub, Finset.sum_sub_distrib]
  have hflip : (∑ i, ⟪dmix P.W x i, y i - x i⟫) = ∑ i, ⟪y i - x i, dmix P.W x i⟫ :=
    Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  rw [hflip]
  simp only [dform, hd, inner_sub_left, inner_sub_right, Finset.sum_sub_distrib]
  linarith only [hcross]

-- Lines 554–562. The stepsize gives 1 - lam + a * Lh ≤ 2, including equality.
theorem DGD.stackBounds (P : DGD n E) (a : ℝ) (ha : 0 < a)
    (hs : a ≤ (1 + P.lam) / P.Lh) (u v : DStack n E) :
    (P.stackF a u + ⟪P.stackG a u, v - u⟫ ≤ P.stackF a v) ∧
    (P.stackF a v ≤ P.stackF a u + ⟪P.stackG a u, v - u⟫ +
      (2 : ℝ) / 2 * ‖v - u‖^2) := by
  have hn : (∑ i, ‖v i‖^2) =
      ∑ i, (‖u i‖^2 + 2 * ⟪u i, v i - u i⟫ + ‖v i - u i‖^2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    linarith only [norm_sub_sq_real (v i) (u i)]
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => P.lower i (u i) (v i)
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    show P.f i (v i) ≤ P.f i (u i) + ⟪P.g i (u i), v i - u i⟫ +
        P.Lh / 2 * ‖v i - u i‖^2 from by
      refine (P.upper i (u i) (v i)).trans ?_
      gcongr
      exact P.Lle i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hn hl hu
  have hm := P.stackFormExpansion (fun i => u i) (fun i => v i)
  simp only [DGD.stackF, DGD.energy, PiLp.inner_apply, DGD.stackG,
    PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, inner_add_left, inner_sub_left,
    real_inner_smul_left, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  constructor
  · linarith only [hn, hm, P.hi (fun i => v i - u i), mul_le_mul_of_nonneg_left hl ha.le]
  · have hstep := mul_le_mul_of_nonneg_right ((le_div_iff₀ P.Lhpos).mp hs)
      (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg ‖v i - u i‖)
    linarith only [hn, hm, P.lo (fun i => v i - u i), mul_le_mul_of_nonneg_left hu ha.le, hstep]

-- At smoothness two, a unit step still cannot increase distance to a minimizer.
theorem dgd_fejer_step (F : E → ℝ) (G : E → E) (w : E)
    (hw : ∀ v, F w ≤ F v)
    (hs : ∀ u v, (F u + ⟪G u, v - u⟫ ≤ F v) ∧
      (F v ≤ F u + ⟪G u, v - u⟫ + (2 : ℝ) / 2 * ‖v - u‖^2)) (u : E) :
    ‖u - G u - w‖ ≤ ‖u - w‖ := by
  have hup := fun x y => (hs x y).2
  have hmin (x : E) : ‖G x‖^2 ≤ 2 * 2 * (F x - F w) := by
    have hl (v : E) : F w + ⟪(0 : E), v - x⟫ ≤ F v := by
      rw [inner_zero_left, add_zero]
      exact hw v
    simpa only [sub_zero] using dgd_support_gap F G 2 (by norm_num) hup x 0 (F w) hl
  have hz : G w = 0 := by
    by_contra hn
    linarith only [hmin w, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)]
  have hl (v : E) : F u + ⟪G u, w - u⟫ + ⟪G u, v - w⟫ ≤ F v := by
    rw [add_assoc, ← inner_add_right, show w - u + (v - w) = v - u by module]
    exact (hs u v).1
  have hr := dgd_support_gap F G 2 (by norm_num) hup w (G u) _ hl
  rw [hz, zero_sub, norm_neg, ← neg_sub u w, inner_neg_right] at hr
  have hc : ‖G u‖^2 ≤ 2 * ⟪G u, u - w⟫ := by linarith only [hmin u, hr]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sub_right_comm, norm_sub_sq_real, real_inner_comm]
  linarith only [hc]

theorem dgd_shifted_mean (hn : 0 < (n : ℝ)) (y : Fin n → E) (z : E) :
    ‖davg y - z‖ ≤ dnorm (fun i => y i - z) / Real.sqrt n := by
  let r := fun i => y i - z
  have hs : davg y - z = davg r := by
    unfold davg r
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, inv_smul_smul₀ hn.ne']
  have hsum : (∑ i, ‖r i‖) ≤ Real.sqrt n * dnorm r := by
    have hdn : 0 ≤ dnorm r := norm_nonneg _
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hdn)
    rw [mul_pow, Real.sq_sqrt hn.le, dnorm_sq]
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1 : ℝ)) (fun i => ‖r i‖)
  rw [hs, davg, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hn).le, inv_mul_le_iff₀ hn]
  refine ((norm_sum_le _ _).trans hsum).trans_eq ?_
  change Real.sqrt n * dnorm r = (n : ℝ) * (dnorm r / Real.sqrt n)
  rw [← mul_div_assoc, eq_div_iff (Real.sqrt_pos.mpr hn).ne', mul_right_comm,
    Real.mul_self_sqrt hn.le]

-- Lines 875–891. Zero initialization makes the initial stacked distance equal to ‖w‖.
theorem DGD.paperBound (P : DGD n E) (a : ℝ) (x : ℕ → Fin n → E)
    (hx : P.run a x) (w : Fin n → E) (z : E)
    (hw : ∀ v, P.stackF a (WithLp.toLp 2 w) ≤ P.stackF a v)
    (hs : ∀ u v, (P.stackF a u + ⟪P.stackG a u, v-u⟫ ≤ P.stackF a v) ∧
      (P.stackF a v ≤ P.stackF a u + ⟪P.stackG a u, v-u⟫ + (2:ℝ)/2 * ‖v-u‖^2))
    (k : ℕ) : ‖davg (x k) - z‖ ≤ dPaperC w z := by
  have hd : ‖WithLp.toLp 2 (x k) - WithLp.toLp 2 w‖ ≤ dnorm w := by
    induction k with
    | zero =>
      have h0 : x 0 = 0 := funext hx.1
      rw [h0, WithLp.toLp_zero, zero_sub, norm_neg]
      exact le_rfl
    | succ k ih =>
      have he : WithLp.toLp 2 (x (k+1)) =
          WithLp.toLp 2 (x k) - P.stackG a (WithLp.toLp 2 (x k)) := by
        rw [WithLp.ext_iff]
        funext i
        change x (k+1) i = x k i - (x k i - dmix P.W (x k) i + a • P.h (x k) i)
        rw [hx.2 k i]
        module
      rw [he]
      exact (dgd_fejer_step (P.stackF a) (P.stackG a) _ hw hs _).trans ih
  apply (dgd_shifted_mean P.npos (x k) z).trans
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (norm_sub_le_norm_sub_add_norm_sub (WithLp.toLp 2 (x k)) (WithLp.toLp 2 w)
    (WithLp.toLp 2 (fun _ : Fin n => z))).trans (add_le_add hd le_rfl)

theorem DGD.noiseNN (P : DGD n E) (a : ℝ) (ha : 0 < a) : 0 ≤ P.noise a :=
  div_nonneg (mul_nonneg (mul_nonneg ha.le P.Dnn) P.Lhpos.le) (sub_pos.mpr P.blt).le

theorem DGD.resCap (P : DGD n E) (a C : ℝ) (z u : E)
    (ha : 0 < a) (hal : a * P.Lbar ≤ 1) (hz : ∀ y, P.obj z ≤ P.obj y)
    (hd : ‖u-z‖ ≤ C) :
    P.res u ≤ ‖P.gbar u‖ * C ∧ a * P.res u ≤ C^2 / 2 := by
  obtain ⟨_, hg, hh⟩ := P.resBounds z hz u
  refine ⟨hg.trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _)), ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hh ha.le,
    mul_le_mul_of_nonneg_right hal (sq_nonneg ‖u-z‖), pow_le_pow_left₀ (norm_nonneg _) hd 2]

theorem DGD.meanDescent (P : DGD n E) (a : ℝ) (x : ℕ → Fin n → E)
    (ha : 0 < a) (hs : a ≤ (1+P.lam)/P.Lh) (hal : a * P.Lbar ≤ 1)
    (hx : P.run a x) (z : E) (hz : ∀ y, P.obj z ≤ P.obj y) (k : ℕ) :
    (P.res (davg (x (k+1))) ≤ P.res (davg (x k)) - a/2 * ‖P.gbar (davg (x k))‖^2 +
      a/2 * (P.noise a)^2) ∧
    (‖davg (x (k+1))-z‖^2 + 2*a*P.res (davg (x (k+1))) ≤
      ‖davg (x k)-z‖^2 + 2*a*P.noise a*‖davg (x (k+1))-z‖) := by
  have hgrad := P.boundGrad a x ha hs hx P.upper
  exact P.resStep a (P.noise a) z (davg (x k)) (davg (x (k+1))) (davg (P.h (x k)))
    ha hal hz (P.meanStep a x hx k) (P.gradError a (x k) ha (P.deviation a x ha hx hgrad k))

-- Distance to a fixed projected solution stays bounded as long as all gaps
-- through k are above the threshold. No minimizer of the stacked energy is used.
theorem DGD.preEntry (P : DGD n E) (a C : ℝ) (x : ℕ → Fin n → E)
    (ha : 0 < a) (hs : a ≤ (1+P.lam)/P.Lh) (hal : a * P.Lbar ≤ 1)
    (hx : P.run a x) (hC : ‖P.proj 0‖ ≤ C) (k : ℕ)
    (hh : ∀ j : ℕ, j ≤ k → C * Real.sqrt 2 * P.noise a < P.res (davg (x j))) :
    ‖davg (x k) - P.proj 0‖ ≤ C := by
  have hc := (norm_nonneg _).trans hC
  have hb := P.noiseNN a ha
  have hstart : ‖davg (x 0) - P.proj 0‖ ≤ C := by
    simpa [davg, hx.1] using hC
  have hab : a * P.noise a ≤ C := by
    have hsb := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hc Real.one_lt_sqrt_two.le) hb) (hh 0 (Nat.zero_le k))
    have hbound := (P.resCap a C _ _ ha hal (P.objOpt 0) hstart).2
    apply le_of_lt
    apply lt_of_mul_lt_mul_left _ hc
    linarith only [hbound, mul_lt_mul_of_pos_left hsb ha, sq_nonneg C]
  induction k with
  | zero => exact hstart
  | succ k ih =>
    have hd := ih (fun j hj => hh j (Nat.le_succ_of_le hj))
    have hu := (P.meanDescent a x ha hs hal hx _ (P.objOpt 0) k).2
    exact dRetain ha hc hb (norm_nonneg _) hab
      (hu.trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hd 2) le_rfl)) (hh _ le_rfl)

theorem DGD.stoppedRate (P : DGD n E) (a C : ℝ) (x : ℕ → Fin n → E)
    (ha : 0 < a) (hs : a ≤ (1+P.lam)/P.Lh) (hal : a * P.Lbar ≤ 1)
    (hx : P.run a x) (hC : ‖P.proj 0‖ ≤ C) :
    dWhile a C (P.noise a) (fun k => P.res (davg (x k))) := by
  have hc := (norm_nonneg _).trans hC
  have hb := P.noiseNN a ha
  apply dUntil ha hc hb (fun _ => P.resNN _)
  intro k hh
  have hd := P.preEntry a C x ha hs hal hx hC k hh
  exact dDecrease ha hc hb (hh k le_rfl)
    (P.resCap a C _ _ ha hal (P.objOpt 0) hd).1
    (P.meanDescent a x ha hs hal hx _ (P.objOpt 0) k).1

theorem DGD.paperCLower (P : DGD n E) (w : Fin n → E) (z : E)
    (hz : ∀ y, P.obj z ≤ P.obj y) : ‖P.proj 0‖ ≤ dPaperC w z := by
  have hm := P.near 0 z (fun y => le_of_mul_le_mul_left (hz y) (inv_pos.mpr P.npos))
  have hw : ‖davg w‖ ≤ dnorm w / Real.sqrt n := by
    simpa only [sub_zero] using dgd_shifted_mean P.npos w (0 : E)
  rw [zero_sub, norm_neg, zero_sub, norm_neg] at hm
  calc
    _ ≤ ‖z‖ := hm
    _ ≤ ‖davg w‖ + ‖davg w-z‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (davg w) (davg w-z)
    _ ≤ _ := by rw [dPaperC, add_div]; exact add_le_add hw (dgd_shifted_mean P.npos w z)

theorem DGD.pointwiseRate (P : DGD n E) (a C : ℝ) (x : ℕ → Fin n → E)
    (ha : 0 < a) (hs : a ≤ (1+P.lam)/P.Lh) (hal : a * P.Lbar ≤ 1)
    (hx : P.run a x) (z : E) (hz : ∀ y, P.obj z ≤ P.obj y)
    (hd : ∀ k, ‖davg (x k) - z‖ ≤ C) :
    dAbove a C (P.noise a) (fun k => P.res (davg (x k))) := by
  have hc := (norm_nonneg _).trans (hd 0)
  have hb := P.noiseNN a ha
  have hcap (k : ℕ) := P.resCap a C z (davg (x k)) ha hal hz (hd k)
  have hstep (k : ℕ) := (P.meanDescent a x ha hs hal hx z hz k).1
  apply dAllAbove ha hc hb (fun _ => P.resNN _)
  · exact fun k h => dDecrease ha hc hb h (hcap k).1 (hstep k)
  · exact fun k h => dNoReturn ha hc hb h (hcap (k+1)).2 (hcap k).1 (hstep k)

theorem prove_claim_4 : claim_4 := by
  intro n E _ _ _ _ P a ha hb x hx
  obtain ⟨hs, ht⟩ := le_min_iff.mp hb
  have hal := (le_div_iff₀ P.Lbpos).mp ht
  refine ⟨fun C => P.stoppedRate a C x ha hs hal hx, ?_⟩
  intro w z hz
  refine ⟨P.paperCLower w z hz, ?_⟩
  intro hw
  exact P.pointwiseRate a _ x ha hs hal hx z hz
    (P.paperBound a x hx w z hw (P.stackBounds a ha hs))

end Audit.A11414
