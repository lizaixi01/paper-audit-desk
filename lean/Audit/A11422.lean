import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11422

open Filter Topology
open scoped BigOperators RealInnerProductSpace

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def davg (x : Fin n → E) : E := (n : ℝ)⁻¹ • ∑ i, x i

noncomputable def dnorm (x : Fin n → E) : ℝ := ‖WithLp.toLp 2 x‖

noncomputable def dmix (W : Fin n → Fin n → ℝ) (x : Fin n → E) (i : Fin n) : E :=
  ∑ j, W i j • x j

noncomputable def dcenter (x : Fin n → E) : Fin n → E := fun i => x i - davg x

noncomputable def ddis (z : E) (x : Fin n → E) : ℝ :=
  Real.sqrt (n : ℝ) * ‖davg x - z‖

noncomputable def derror (z : E) (x : Fin n → E) : ℝ := dnorm (fun i => x i - z)

-- Starting at s, a block of length b acts by W(s+b-1) ... W(s).
noncomputable def dgBlock (W : ℕ → Fin n → Fin n → ℝ) (s : ℕ) (x : Fin n → E) :
    ℕ → Fin n → E
  | 0 => x
  | t+1 => dmix (W (s+t)) (dgBlock W s x t)

-- The spectral norm is the supremum of the scalar column gains.
def dgGains (W : ℕ → Fin n → Fin n → ℝ) (B : ℕ) : Set ℝ :=
  {r | ∃ (s : ℕ) (x : Fin n → ℝ), 0 < dnorm x ∧
    r = dnorm (dgBlock W s x B - fun _ => davg x) / dnorm x}

-- [REPAIR] Implicit convention: lines 592, 652 and 789–796 need n ≥ 1 for averages and standard nonnegative double stochasticity. Row and column sums alone allow signed expansions.
structure Dig (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  size : 0 < n
  W : ℕ → Fin n → Fin n → ℝ
  edge : ℕ → Fin n → Fin n → Prop
  undirected : ∀ k i j, edge k i j ↔ edge k j i
  support : ∀ k i j, i ≠ j → ¬edge k j i → W k i j = 0
  nonneg : ∀ k i j, 0 ≤ W k i j
  row : ∀ k i, ∑ j, W k i j = 1
  col : ∀ k j, ∑ i, W k i j = 1
  B : ℕ
  Bpos : 0 < B
  δ : ℝ
  spec : IsLUB (dgGains W B) δ
  gap : δ < 1
  f : Fin n → E → ℝ
  g : Fin n → E → E
  L : Fin n → ℝ
  Lpos : ∀ i, 0 < L i
  Lh : ℝ
  Lmax : IsGreatest (Set.range L) Lh
  grad : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x
  lip : ∀ i x y, ‖g i x - g i y‖ ≤ L i * ‖x - y‖
  m : Fin n → ℝ
  mnn : ∀ i, 0 ≤ m i
  mpos : ∃ i, 0 < m i
  strong : ∀ i x y, f i y + ⟪g i y, x - y⟫ + m i / 2 * ‖x - y‖^2 ≤ f i x

noncomputable def Dig.mu (P : Dig n E) : ℝ := (n : ℝ)⁻¹ * ∑ i, P.m i

noncomputable def Dig.total (P : Dig n E) (u : E) : ℝ := ∑ i, P.f i u

noncomputable def Dig.obj (P : Dig n E) (u : E) : ℝ := (n : ℝ)⁻¹ * P.total u

noncomputable def Dig.h (P : Dig n E) (x : Fin n → E) (i : Fin n) : E := P.g i (x i)

def Dig.run (P : Dig n E) (a : ℝ) (x y : ℕ → Fin n → E) : Prop :=
  y 0 = P.h (x 0) ∧
  (∀ k, x (k+1) = dmix (P.W k) (x k) - a • y k) ∧
  ∀ k, y (k+1) = dmix (P.W k) (y k) + (P.h (x (k+1)) - P.h (x k))

noncomputable def dgJ (n B : ℕ) (L μ : ℝ) : ℝ :=
  3 * (L / μ) * (B : ℝ)^2 * (1 + 4 * Real.sqrt (n : ℝ) * Real.sqrt (L / μ))

noncomputable def dgCut (μ J δ : ℝ) : ℝ :=
  (3/2) * (Real.sqrt (J^2 + (1-δ^2)*J) - δ*J)^2 / (μ*J*(J+1)^2)

noncomputable def dgRate (B : ℕ) (a μ J δ : ℝ) : ℝ :=
  if a ≤ dgCut μ J δ then
    (1 - a*μ/(3/2)) ^ (1/(2*(B : ℝ)) : ℝ)
  else (Real.sqrt (a*μ*J/(3/2)) + δ) ^ (1/(B : ℝ) : ℝ)

noncomputable def dgMax (a μ J δ : ℝ) : ℝ :=
  max (Real.sqrt (1 - a*μ/(3/2))) (Real.sqrt (a*μ*J/(3/2)) + δ)

-- [REPAIR] Stronger bound: lines 597 and 1351–1358. Give a closed formula for a strictly geometric bound on the whole interval, including equality in the step restriction.
noncomputable def dgRhoZero (B : ℕ) (a L μ δ : ℝ) : ℝ :=
  (max (Real.sqrt (1 - a*μ/(3/2)))
    (Real.sqrt (2*a*L*(B : ℝ)^2*(1+2*Real.sqrt (L/μ))) + δ)) ^ ((B : ℝ)⁻¹)

-- [REPAIR] TYPO_FIX: lines 597, 1353–1358 and 1385–1427. The printed λ is one at the included upper step, so a strict rate using it there is impossible. Replace only that value for the strict estimate.
noncomputable def dgRhoStar (n B : ℕ) (a L μ δ : ℝ) : ℝ :=
  if a = (3/2)*(1-δ)^2 / (μ * dgJ n B L μ) then dgRhoZero B a L μ δ
  else dgRate B a μ (dgJ n B L μ) δ

structure dgGood (B : ℕ) (a L μ δ ρ : ℝ) : Prop where
  pos : 0 < ρ
  lt_one : ρ < 1
  gap : δ < ρ ^ B
  step : 1 + a*μ/4 ≤ (1 + a*μ) * ρ^2
  gain : 2*a*L*(B : ℝ)^2*(1+2*Real.sqrt (L/μ)) ≤ (ρ^B - δ)^2

structure dgWindows (B : ℕ) (a L δ : ℝ) (e q h : ℕ → ℝ) : Prop where
  xstep : ∀ k, e (k+B) ≤ δ*e k + a * ∑ i ∈ Finset.range B, h (k+i)
  ystep : ∀ k, h (k+B) ≤ δ*h k + L * ∑ i ∈ Finset.range B, (q (k+i+1) + q (k+i))

structure dgSeq (B : ℕ) (a L μ δ : ℝ) (e d q h : ℕ → ℝ) : Prop where
  enn : ∀ k, 0 ≤ e k
  dnn : ∀ k, 0 ≤ d k
  qnn : ∀ k, 0 ≤ q k
  hnn : ∀ k, 0 ≤ h k
  qle : ∀ k, q k ≤ d k + e k
  descent : ∀ k, (1+a*μ) * d (k+1)^2 ≤ d k^2 + a*L * e k^2
  windows : dgWindows B a L δ e q h

theorem Dig.npos (P : Dig n E) : 0 < (n : ℝ) := by exact_mod_cast P.size

theorem Dig.Lle (P : Dig n E) (i : Fin n) : P.L i ≤ P.Lh := P.Lmax.2 ⟨i, rfl⟩

theorem Dig.Lhpos (P : Dig n E) : 0 < P.Lh := by
  obtain ⟨i, hi⟩ := P.Lmax.1
  exact hi ▸ P.Lpos i

theorem Dig.mupos (P : Dig n E) : 0 < P.mu := by
  obtain ⟨i, hi⟩ := P.mpos
  exact mul_pos (inv_pos.mpr P.npos)
    (Finset.sum_pos' (fun j _ => P.mnn j) ⟨i, Finset.mem_univ _, hi⟩)

theorem Dig.nmu (P : Dig n E) : (n : ℝ) * P.mu = ∑ i, P.m i := by
  rw [Dig.mu, ← mul_assoc, mul_inv_cancel₀ P.npos.ne', one_mul]

theorem dnorm_sq {U : Type} [NormedAddCommGroup U] (x : Fin n → U) :
    dnorm x ^ 2 = ∑ i, ‖x i‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ (WithLp.toLp 2 x)

theorem dnorm_nn {U : Type} [NormedAddCommGroup U] (x : Fin n → U) : 0 ≤ dnorm x :=
  norm_nonneg _

theorem dgGains_nonempty (W : ℕ → Fin n → Fin n → ℝ) (B : ℕ) (hn : 0 < n) :
    (dgGains W B).Nonempty := by
  let x : Fin n → ℝ := fun _ => 1
  have hx : 0 < dnorm x := by
    have hs : dnorm x ^ 2 = (n : ℝ) := by simp [dnorm_sq, x]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    nlinarith only [dnorm_nn x, hs, hn']
  exact ⟨_, 0, x, hx, rfl⟩

theorem Dig.deltaNN (P : Dig n E) : 0 ≤ P.δ := by
  obtain ⟨r, hr⟩ := dgGains_nonempty P.W P.B P.size
  refine le_trans ?_ (P.spec.1 hr)
  rcases hr with ⟨k, x, hx, rfl⟩
  exact div_nonneg (dnorm_nn _) hx.le

theorem dcenter_sum (hn : 0 < (n : ℝ)) (y : Fin n → E) :
    ∑ i, dcenter y i = 0 := by
  simp only [dcenter, davg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn.ne', one_smul,
    sub_self]

-- [REPAIR] Equivalent coordinates: lines 591–595, 632–652 use positive-dimensional Euclidean space. All such spaces are covered by the nontrivial finite-dimensional real inner product space E.
-- [REPAIR] Implicit convention: lines 592, 652 and 789–796 use n ≥ 1 and double stochasticity including nonnegative weights as in Dig, without symmetry of W.
-- [REPAIR] TYPO_FIX: lines 597, 1353–1358 and 1385–1427. The reading λ < 1 fails exactly at the largest step. Keep the original λ and all steps. Only the strict estimate uses dgRhoStar at that endpoint.
-- [REPAIR] Stronger bound: lines 597 and 1353–1358. In addition to the literal bound using λ, give two explicit strict rates for every step with the same constant for all k on each orbit.
-- [REPAIR] Additional conclusions: give an orbit for every start (lines 704–708), the exact equality and strict cases for λ (lines 1353–1358) and the corrected block gap (line 1385).
def claim_1 : Prop :=
  ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (P : Dig n E) (a : ℝ),
    0 < a → a ≤ (3/2)*(1-P.δ)^2 / (P.mu * dgJ n P.B P.Lh P.mu) →
    let amax := (3/2)*(1-P.δ)^2 / (P.mu * dgJ n P.B P.Lh P.mu)
    let ℓ := dgRate P.B a P.mu (dgJ n P.B P.Lh P.mu) P.δ
    let ρ₀ := dgRhoZero P.B a P.Lh P.mu P.δ
    let ρs := dgRhoStar n P.B a P.Lh P.mu P.δ
    0 < ℓ ∧ ℓ ≤ 1 ∧ (ℓ < 1 ↔ a < amax) ∧ (ℓ = 1 ↔ a = amax) ∧
    0 < ρ₀ ∧ ρ₀ < 1 ∧ 0 < ρs ∧ ρs < 1 ∧ ρ₀ ≤ ρs ∧ ρs ≤ ℓ ∧
    (ρs = ℓ ↔ a < amax) ∧ (a = amax → ρs = ρ₀ ∧ ρs < ℓ) ∧
    P.δ < ρs ^ P.B ∧ ρs ^ P.B < 1 ∧
    (∀ u : Fin n → E, ∃ x y : ℕ → Fin n → E, x 0 = u ∧ P.run a x y) ∧
    ∃ z : E, (∀ w, P.obj z ≤ P.obj w) ∧ (∀ u, (∀ w, P.obj u ≤ P.obj w) → u = z) ∧
    ∀ x y, P.run a x y →
      Tendsto (fun k => WithLp.toLp 2 (x k)) atTop
        (𝓝 (WithLp.toLp 2 (fun _ : Fin n => z))) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ k, derror z (x k) ≤ C * ℓ ^ k ∧
        derror z (x k) ≤ C * ρs ^ k ∧ derror z (x k) ≤ C * ρ₀ ^ k

-- The comparison of the two sets of constants uses a nonzero direction,
-- available since the paper specifies p ≥ 1 on line 650.
theorem Dig.mle [Nontrivial E] (P : Dig n E) (i : Fin n) : P.m i ≤ P.L i := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hlo := P.strong i u 0
  have hhi := P.strong i 0 u
  rw [sub_zero] at hlo
  rw [zero_sub, inner_neg_right, norm_neg] at hhi
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hu))).mp
  calc
    _ ≤ ⟪P.g i u - P.g i 0, u⟫ := by
      rw [inner_sub_left]
      linarith only [hlo, hhi]
    _ ≤ ‖P.g i u - P.g i 0‖ * ‖u‖ := real_inner_le_norm _ _
    _ ≤ P.L i * ‖u - 0‖ * ‖u‖ :=
      mul_le_mul_of_nonneg_right (P.lip i u 0) (norm_nonneg _)
    _ = _ := by rw [sub_zero, sq, mul_assoc]

theorem Dig.mu_le [Nontrivial E] (P : Dig n E) : P.mu ≤ P.Lh := by
  apply (mul_le_mul_iff_right₀ P.npos).mp
  rw [P.nmu]
  calc
    _ ≤ ∑ _i : Fin n, P.Lh := Finset.sum_le_sum (fun i _ => (P.mle i).trans (P.Lle i))
    _ = _ := by simp

theorem dgJ_lower (n B : ℕ) (L μ : ℝ) (hn : 0 < n) (hB : 0 < B)
    (hm : 0 < μ) (hmL : μ ≤ L) : 15 * L ≤ μ * dgJ n B L μ := by
  have hk : 1 ≤ L / μ := (le_div_iff₀ hm).mpr (by simpa using hmL)
  have hk0 := zero_le_one.trans hk
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hb1 : 1 ≤ (B : ℝ) := by exact_mod_cast hB
  have hs : 5 ≤ 1 + 4 * Real.sqrt (n : ℝ) * Real.sqrt (L / μ) := by
    have h := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hn1)
      (Real.one_le_sqrt.mpr hk)
    linarith only [h]
  calc
    15 * L = μ * (3 * (L / μ) * 1 * 5) := by field_simp; ring
    _ ≤ μ * (3 * (L / μ) * (B : ℝ)^2 *
          (1 + 4 * Real.sqrt (n : ℝ) * Real.sqrt (L / μ))) := by
      have hb2 : 1 ≤ (B : ℝ)^2 := one_le_pow₀ hb1
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hb2 (by positivity)) hs (by norm_num)
          (by positivity)) hm.le
    _ = _ := rfl

theorem Dig.steps [Nontrivial E] (P : Dig n E) (a : ℝ) (ha : 0 < a)
    (hstep : a ≤ (3/2)*(1-P.δ)^2 / (P.mu * dgJ n P.B P.Lh P.mu)) :
    0 < dgJ n P.B P.Lh P.mu ∧ a * P.mu ≤ 1/10 ∧ a * P.Lh ≤ 1 := by
  have hL := P.Lhpos
  have hm := P.mupos
  have hJ : 0 < dgJ n P.B P.Lh P.mu := by
    have hB := P.Bpos
    unfold dgJ
    positivity
  have hs := (le_div_iff₀ (mul_pos hm hJ)).mp hstep
  have hd : (1-P.δ)^2 ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr P.gap.le) (sub_le_self 1 P.deltaNN)
  have hb := mul_le_mul_of_nonneg_left
    (dgJ_lower n P.B P.Lh P.mu P.size P.Bpos hm P.mu_le) ha.le
  have hsmall : a * P.Lh ≤ 1/10 := by linarith only [hs, hd, hb]
  exact ⟨hJ, (mul_le_mul_of_nonneg_left P.mu_le ha.le).trans hsmall, by linarith only [hsmall]⟩

theorem dgAvgMix (W : Fin n → Fin n → ℝ) (hc : ∀ j, ∑ i, W i j = 1)
    (x : Fin n → E) : davg (dmix W x) = davg x := by
  unfold davg dmix
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hc, one_smul]

theorem dgAvgAdd (u v : Fin n → E) : davg (u + v) = davg u + davg v := by
  simp only [davg, Pi.add_apply, Finset.sum_add_distrib, smul_add]

theorem dgAvgSub (u v : Fin n → E) : davg (u - v) = davg u - davg v := by
  simp only [davg, Pi.sub_apply, Finset.sum_sub_distrib, smul_sub]

theorem dgAvgSmul (a : ℝ) (v : Fin n → E) : davg (a • v) = a • davg v := by
  simp only [davg, Pi.smul_apply, ← Finset.smul_sum]
  rw [smul_comm ((n : ℝ)⁻¹) a]

theorem Dig.mean (P : Dig n E) (a : ℝ) (x y : ℕ → Fin n → E) (hrun : P.run a x y)
    (k : ℕ) : davg (x (k+1)) = davg (x k) - a • davg (P.h (x k)) := by
  have ht (t : ℕ) : davg (y t) = davg (P.h (x t)) := by
    induction t with
    | zero => rw [hrun.1]
    | succ t ih =>
      rw [hrun.2.2 t, dgAvgAdd, dgAvgSub, dgAvgMix _ (P.col t), ih,
        add_comm, sub_add_cancel]
  rw [hrun.2.1 k, dgAvgSub, dgAvgMix _ (P.col k), dgAvgSmul, ht]

theorem dgError_le (z : E) (x : Fin n → E) :
    derror z x ≤ ddis z x + dnorm (dcenter x) := by
  let u : Fin n → E := fun _ => davg x - z
  have hu : dnorm u = ddis z x := by
    have hd : 0 ≤ ddis z x := by unfold ddis; positivity
    apply (sq_eq_sq₀ (dnorm_nn u) hd).mp
    rw [dnorm_sq, ddis, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp [u]
  have hx : (fun i => x i - z) = u + dcenter x := by
    funext i
    change x i - z = (davg x - z) + (x i - davg x)
    rw [add_comm, sub_add_sub_cancel]
  rw [derror, hx, ← hu]
  exact norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 (dcenter x))

theorem Dig.unique (P : Dig n E) (z : E)
    (hz : ∀ w : E, P.total z + (n : ℝ) * P.mu / 2 * ‖w-z‖^2 ≤ P.total w) :
    (∀ w, P.obj z ≤ P.obj w) ∧ (∀ u, (∀ w, P.obj u ≤ P.obj w) → u = z) := by
  have hc := half_pos (mul_pos P.npos P.mupos)
  have hi := inv_pos.mpr P.npos
  constructor
  · intro w
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (mul_nonneg hc.le (sq_nonneg _))).trans (hz w)) hi.le
  · intro u hu
    by_contra hne
    have hp := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    have hlt : P.total z < P.total u := (lt_add_of_pos_right _ hp).trans_le (hz u)
    exact (not_lt.mpr (hu z)) (mul_lt_mul_of_pos_left hlt hi)

-- Every initial stack admits an orbit of Algorithm 1.
theorem Dig.orbit (P : Dig n E) (a : ℝ) (u : Fin n → E) :
    ∃ x y : ℕ → Fin n → E, x 0 = u ∧ P.run a x y := by
  let nextX (k : ℕ) (v : (Fin n → E) × (Fin n → E)) := dmix (P.W k) v.1 - a • v.2
  let s : ℕ → (Fin n → E) × (Fin n → E) :=
    Nat.rec (motive := fun _ => (Fin n → E) × (Fin n → E)) (u, P.h u)
      (fun k v => (nextX k v, dmix (P.W k) v.2 + (P.h (nextX k v) - P.h v.1)))
  exact ⟨fun k => (s k).1, fun k => (s k).2, rfl, rfl, fun k => rfl, fun k => rfl⟩

theorem dgConverges {U : Type} [NormedAddCommGroup U]
    (z : U) (x : ℕ → Fin n → U) (ρ C : ℝ) (hr : 0 < ρ) (hr1 : ρ < 1)
    (hbound : ∀ k, derror z (x k) ≤ C * ρ ^ k) :
    Tendsto (fun k => WithLp.toLp 2 (x k)) atTop (𝓝 (WithLp.toLp 2 (fun _ : Fin n => z))) := by
  have ht : Tendsto (fun k : ℕ => C * ρ ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) hbound

-- The positive sum of local curvatures yields both attainment and quadratic growth.
theorem Dig.minBound [FiniteDimensional ℝ E] (P : Dig n E) :
    ∃ z : E, ∀ w : E, P.total z + (n : ℝ) * P.mu / 2 * ‖w-z‖^2 ≤ P.total w := by
  let G (y : E) := ∑ i, P.g i y
  let c := (n : ℝ) * P.mu / 2
  have hc : 0 < c := half_pos (mul_pos P.npos P.mupos)
  have hgrad (y : E) : HasFDerivAt P.total (innerSL ℝ (G y)) y := by
    unfold G Dig.total
    rw [map_sum]
    exact HasFDerivAt.fun_sum fun i _ => P.grad i y
  have hstrong (x y : E) :
      P.total y + ⟪G y, x-y⟫ + c * ‖x-y‖^2 ≤ P.total x := by
    simpa only [G, c, Dig.total, P.nmu, sum_inner, Finset.sum_add_distrib,
      Finset.sum_div, Finset.sum_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => P.strong i x y)
  have hcont : Continuous P.total := continuous_iff_continuousAt.mpr
    fun y => (hgrad y).continuousAt
  have hfar : ∀ᶠ x in cocompact E, P.total 0 ≤ P.total x := by
    refine ((tendsto_norm_cocompact_atTop (E := E)).eventually
      (eventually_ge_atTop (‖G 0‖ / c))).mono ?_
    intro x hx
    have h := hstrong x 0
    rw [sub_zero] at h
    have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hx) (norm_nonneg x)
    linarith only [h, hmul, neg_le_of_abs_le (abs_real_inner_le_norm (G 0) x)]
  obtain ⟨z, hz⟩ := hcont.exists_forall_le' 0 hfar
  have hloc : IsLocalMin P.total z := Filter.Eventually.of_forall hz
  have hzero := hloc.hasFDerivAt_eq_zero (hgrad z)
  refine ⟨z, fun w => ?_⟩
  have h := hstrong w z
  rw [← innerSL_apply_apply, hzero, zero_apply, add_zero] at h
  exact h

theorem Dig.upper (P : Dig n E) (i : Fin n) (x y : E) :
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

-- Splitting the squared distances at the mean cancels the mixed term.
theorem descentVariance (hn : 0 < (n : ℝ)) (u : Fin n → E) (w : E) :
    (∑ i, ‖w - u i‖^2) = dnorm (dcenter u)^2 + (n : ℝ) * ‖w - davg u‖^2 := by
  calc
    _ = ∑ i, (‖dcenter u i‖^2 - 2 * ⟪dcenter u i, w - davg u⟫ + ‖w - davg u‖^2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← norm_sub_sq_real, norm_sub_rev w (u i), dcenter, sub_sub_sub_cancel_right]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← sum_inner, dcenter_sum hn, inner_zero_left, dnorm_sq]
      simp

theorem Dig.descentGap (P : Dig n E) (u : Fin n → E) (w z : E) :
    P.total w - P.total z ≤ ⟪∑ i, P.h u i, w - z⟫ +
      P.Lh / 2 * (dnorm (dcenter u)^2 + (n : ℝ) * ‖w - davg u‖^2) := by
  rw [← descentVariance P.npos, Dig.total, Dig.total, ← Finset.sum_sub_distrib,
    sum_inner, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hu : P.f i w ≤ P.f i (u i) + ⟪P.g i (u i), w - u i⟫ +
      P.Lh / 2 * ‖w - u i‖^2 := by
    refine (P.upper i (u i) w).trans ?_
    gcongr
    exact P.Lle i
  have hm := mul_nonneg (div_nonneg (P.mnn i) (by norm_num : (0 : ℝ) ≤ 2))
    (sq_nonneg ‖z - u i‖)
  simp only [Dig.h, inner_sub_right] at hu ⊢
  have hl := P.strong i z (u i)
  rw [inner_sub_right] at hl
  linarith only [hu, hl, hm]

theorem Dig.descent (P : Dig n E) (z : E)
    (hz : ∀ w : E, P.total z + (n : ℝ) * P.mu / 2 * ‖w-z‖^2 ≤ P.total w)
    (a : ℝ) (ha : 0 < a) (haL : a * P.Lh ≤ 1) (u v : Fin n → E)
    (hmean : davg v = davg u - a • davg (P.h u)) :
    (1 + a * P.mu) * ddis z v ^ 2 ≤ ddis z u ^ 2 + a * P.Lh * dnorm (dcenter u) ^ 2 := by
  have hstep : (n : ℝ) • (davg u - davg v) = a • ∑ i, P.h u i := by
    have hsum : (n : ℝ) • davg (P.h u) = ∑ i, P.h u i := by
      rw [davg, smul_smul, mul_inv_cancel₀ P.npos.ne', one_smul]
    rw [hmean, sub_sub_cancel, smul_comm, hsum]
  have hinner := congrArg (fun b : E => ⟪b, davg v - z⟫) hstep
  simp only [real_inner_smul_left] at hinner
  have hid : ‖davg u-z‖^2 = ‖davg v - davg u‖^2 +
      2 * ⟪davg u - davg v, davg v - z⟫ + ‖davg v-z‖^2 := by
    rw [norm_sub_rev (davg v) (davg u), ← norm_add_sq_real, sub_add_sub_cancel]
  have hgap : (n : ℝ) * P.mu / 2 * ‖davg v-z‖^2 ≤ P.total (davg v) - P.total z := by
    linarith only [hz (davg v)]
  have hbound := hgap.trans (P.descentGap u (davg v) z)
  have hsmall := mul_le_mul_of_nonneg_right haL
    (mul_nonneg P.npos.le (sq_nonneg ‖davg v - davg u‖))
  simp only [ddis, mul_pow, Real.sq_sqrt P.npos.le]
  linarith only [mul_le_mul_of_nonneg_left hbound ha.le, hsmall, hinner,
    congrArg (fun r : ℝ => (n : ℝ) * r) hid]

theorem spectralScalar (P : Dig n E) (k : ℕ) (x : Fin n → ℝ) :
    dnorm (dgBlock P.W k x P.B - fun _ => davg x) ≤ P.δ * dnorm x := by
  rcases (dnorm_nn x).eq_or_lt with hx | hx
  · have hx0 : x = 0 := by
      simpa only [dnorm, norm_eq_zero, WithLp.toLp_eq_zero] using hx.symm
    subst x
    have hz (t : ℕ) : dgBlock P.W k (0 : Fin n → ℝ) t = 0 := by
      induction t with
      | zero => rfl
      | succ t ih =>
        funext i
        simp [dgBlock, dmix, ih]
    rw [hz, show davg (0 : Fin n → ℝ) = 0 by simp [davg]]
    change dnorm ((0 : Fin n → ℝ) - 0) ≤ P.δ * dnorm (0 : Fin n → ℝ)
    simp [dnorm]
  · exact (div_le_iff₀ hx).mp (P.spec.1 ⟨k, x, hx, rfl⟩)

theorem spectralBlock (W : ℕ → Fin n → Fin n → ℝ) (k t : ℕ) (x : Fin n → E)
    (v : E) (i : Fin n) :
    ⟪v, dgBlock W k x t i⟫ = dgBlock W k (fun j => ⟪v, x j⟫) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [dgBlock, dmix, inner_sum, real_inner_smul_right, ih, smul_eq_mul]

theorem spectralColumns {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (x : Fin n → E) :
    dnorm x ^ 2 = ∑ j, dnorm (fun i => ⟪b j, x i⟫) ^ 2 := by
  simp_rw [dnorm_sq]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => b.sum_sq_norm_inner_right (x i)

theorem Dig.lift [FiniteDimensional ℝ E] (P : Dig n E) :
    ∀ (k : ℕ) (x : Fin n → E),
      dnorm (dgBlock P.W k x P.B - fun _ => davg x) ≤ P.δ * dnorm x := by
  intro k x
  let b := stdOrthonormalBasis ℝ E
  apply (sq_le_sq₀ (dnorm_nn _) (mul_nonneg P.deltaNN (dnorm_nn x))).mp
  rw [mul_pow, spectralColumns b, spectralColumns b x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  apply (sq_le_sq₀ (dnorm_nn _) (mul_nonneg P.deltaNN (dnorm_nn _))).mpr
  have hc : (fun i : Fin n => ⟪b j, (dgBlock P.W k x P.B - (fun _ : Fin n => davg x) :
      Fin n → E) i⟫) =
      dgBlock P.W k (fun i => ⟪b j, x i⟫) P.B -
        fun _ => davg (fun i => ⟪b j, x i⟫) := by
    funext i
    simp only [Pi.sub_apply, inner_sub_right, spectralBlock, davg, real_inner_smul_right,
      inner_sum, smul_eq_mul]
  rw [hc]
  exact spectralScalar P k _

theorem accumRow (w : Fin n → ℝ) (hn : ∀ j, 0 ≤ w j) (hr : ∑ j, w j = 1)
    (x : Fin n → E) : ‖∑ j, w j • x j‖ ^ 2 ≤ ∑ j, w j * ‖x j‖ ^ 2 := by
  let y := ∑ j, w j • x j
  have hs : (∑ j, 2 * ⟪y, w j • x j⟫) ≤
      ∑ j, (w j * ‖y‖ ^ 2 + w j * ‖x j‖ ^ 2) := by
    apply Finset.sum_le_sum
    intro j _
    have hj : 2 * ⟪y, x j⟫ ≤ ‖y‖ ^ 2 + ‖x j‖ ^ 2 := by
      linarith only [norm_sub_sq_real y (x j), sq_nonneg ‖y - x j‖]
    rw [real_inner_smul_right, mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left hj (hn j)
  rw [← Finset.mul_sum, ← inner_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    hr, one_mul] at hs
  change 2 * ⟪y, y⟫ ≤ ‖y‖ ^ 2 + ∑ j, w j * ‖x j‖ ^ 2 at hs
  rw [real_inner_self_eq_norm_sq] at hs
  change ‖y‖ ^ 2 ≤ _
  linarith only [hs]

theorem dgMixBound (W : Fin n → Fin n → ℝ) (hn : ∀ i j, 0 ≤ W i j)
    (hr : ∀ i, ∑ j, W i j = 1) (hc : ∀ j, ∑ i, W i j = 1) (x : Fin n → E) :
    dnorm (dmix W x) ≤ dnorm x := by
  apply le_of_sq_le_sq _ (dnorm_nn x)
  rw [dnorm_sq, dnorm_sq]
  calc
    ∑ i, ‖dmix W x i‖ ^ 2 ≤ ∑ i, ∑ j, W i j * ‖x j‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => accumRow (W i) (hn i) (hr i) x)
    _ = ∑ j, ‖x j‖ ^ 2 := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hc, one_mul]

theorem accumCenter (P : Dig n E) (k : ℕ) (x t : Fin n → E) :
    dcenter (dmix (P.W k) x + t) = dmix (P.W k) (dcenter x) + dcenter t := by
  have hs : ∑ i, dmix (P.W k) x i = ∑ i, x i := by
    unfold dmix
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, P.col, one_smul]
  have ha : davg (dmix (P.W k) x + t) = davg x + davg t := by
    simp only [davg, Pi.add_apply, Finset.sum_add_distrib, hs, smul_add]
  funext i
  have hm : dmix (P.W k) (dcenter x) i = dmix (P.W k) x i - davg x := by
    unfold dmix dcenter
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, P.row, one_smul]
  change dmix (P.W k) x i + t i - davg (dmix (P.W k) x + t) =
    dmix (P.W k) (dcenter x) i + (t i - davg t)
  rw [ha, hm, sub_add_sub_comm]

theorem accumTriangle {U : Type} [NormedAddCommGroup U] (x t : Fin n → U) :
    dnorm (x + t) ≤ dnorm x + dnorm t :=
  norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 t)

theorem accumPerturb (P : Dig n E) (x t : ℕ → Fin n → E)
    (hx : ∀ k, x (k+1) = dmix (P.W k) (x k) + t k) (k b : ℕ) :
    dnorm (dcenter (x (k+b)) - dgBlock P.W k (dcenter (x k)) b) ≤
      ∑ i ∈ Finset.range b, dnorm (dcenter (t (k+i))) := by
  induction b with
  | zero => simp [dgBlock, dnorm]
  | succ b ih =>
    let u := dcenter (x (k+b))
    let v := dgBlock P.W k (dcenter (x k)) b
    have he : dcenter (x (k + b.succ)) - dgBlock P.W k (dcenter (x k)) b.succ =
        dmix (P.W (k+b)) (u-v) + dcenter (t (k+b)) := by
      rw [Nat.add_succ, hx, accumCenter, dgBlock]
      have hm : dmix (P.W (k+b)) (u-v) =
          dmix (P.W (k+b)) u - dmix (P.W (k+b)) v := by
        funext i
        simp only [dmix, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
      rw [hm]
      exact add_sub_right_comm _ _ _
    rw [he, Finset.sum_range_succ]
    exact (accumTriangle _ _).trans (add_le_add
      ((dgMixBound _ (P.nonneg (k+b)) (P.row (k+b)) (P.col (k+b)) (u-v)).trans ih) le_rfl)

theorem Dig.accum (P : Dig n E)
    (hspec : ∀ (k : ℕ) (x : Fin n → E),
      dnorm (dgBlock P.W k x P.B - fun _ => davg x) ≤ P.δ * dnorm x) :
    ∀ (x t : ℕ → Fin n → E), (∀ k, x (k+1) = dmix (P.W k) (x k) + t k) →
    ∀ k, dnorm (dcenter (x (k+P.B))) ≤ P.δ * dnorm (dcenter (x k)) +
      ∑ i ∈ Finset.range P.B, dnorm (dcenter (t (k+i))) := by
  intro x t hx k
  let v := dgBlock P.W k (dcenter (x k)) P.B
  have hz : (fun _ : Fin n => davg (dcenter (x k))) = (0 : Fin n → E) := by
    funext i
    simp only [davg, dcenter_sum P.npos, smul_zero, Pi.zero_apply]
  have hs : dnorm v ≤ P.δ * dnorm (dcenter (x k)) := by
    simpa only [hz, sub_zero] using hspec k (dcenter (x k))
  have ht := accumTriangle v (dcenter (x (k+P.B)) - v)
  rw [add_comm v, sub_add_cancel] at ht
  exact ht.trans (add_le_add hs (accumPerturb P x t hx k P.B))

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

theorem Dig.windowLip (P : Dig n E) (u v : Fin n → E) :
    dnorm (P.h u - P.h v) ≤ P.Lh * dnorm (u - v) := by
  apply le_of_sq_le_sq _ (mul_nonneg P.Lhpos.le (dnorm_nn _))
  rw [dnorm_sq, mul_pow, dnorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (P.lip i (u i) (v i)).trans (mul_le_mul_of_nonneg_right (P.Lle i) (norm_nonneg _))

theorem Dig.windowDiff (P : Dig n E) (z : E) (u v : Fin n → E) :
    dnorm (dcenter (P.h u - P.h v)) ≤ P.Lh * (derror z u + derror z v) := by
  refine (dcenter_norm_le P.npos _).trans ((P.windowLip u v).trans ?_)
  apply mul_le_mul_of_nonneg_left _ P.Lhpos.le
  have he : u - v = (fun i => u i - z) - (fun i => v i - z) := by
    funext i
    exact (sub_sub_sub_cancel_right (u i) (v i) z).symm
  rw [he]
  unfold derror dnorm
  rw [WithLp.toLp_sub]
  exact norm_sub_le _ _

theorem Dig.windows (P : Dig n E)
    (haccum : ∀ (x t : ℕ → Fin n → E), (∀ k, x (k+1) = dmix (P.W k) (x k) + t k) →
      ∀ k, dnorm (dcenter (x (k+P.B))) ≤ P.δ * dnorm (dcenter (x k)) +
        ∑ i ∈ Finset.range P.B, dnorm (dcenter (t (k+i))))
    (a : ℝ) (ha : 0 < a) (z : E) (x y : ℕ → Fin n → E) (hrun : P.run a x y) :
    dgWindows P.B a P.Lh P.δ (fun k => dnorm (dcenter (x k)))
      (fun k => derror z (x k)) (fun k => dnorm (dcenter (y k))) := by
  constructor
  · intro k
    have hx : ∀ j, x (j+1) = dmix (P.W j) (x j) + (-a) • y j := by
      intro j
      rw [hrun.2.1 j, neg_smul, sub_eq_add_neg]
    refine (haccum x (fun j => (-a) • y j) hx k).trans ?_
    rw [Finset.mul_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
    have he : dcenter ((-a) • y (k+i)) = (-a) • dcenter (y (k+i)) := by
      funext j
      simp only [dcenter, davg, Pi.smul_apply, ← Finset.smul_sum, smul_sub]
      rw [smul_comm ((n : ℝ)⁻¹) (-a)]
    change dnorm (dcenter ((-a) • y (k+i))) ≤ a * dnorm (dcenter (y (k+i)))
    apply le_of_eq
    unfold dnorm
    rw [he, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ha]
  · intro k
    refine (haccum y (fun j => P.h (x (j+1)) - P.h (x j)) hrun.2.2 k).trans ?_
    rw [Finset.mul_sum]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => P.windowDiff z (x (k+i+1)) (x (k+i)))

-- The supremum defining δ exists before imposing the strict gap below one.
theorem dgGains_lub (W : ℕ → Fin n → Fin n → ℝ) (B : ℕ) (hn : 0 < n)
    (hp : ∀ k i j, 0 ≤ W k i j) (hr : ∀ k i, ∑ j, W k i j = 1)
    (hc : ∀ k j, ∑ i, W k i j = 1) : ∃ δ : ℝ, IsLUB (dgGains W B) δ := by
  refine ⟨_, isLUB_csSup (dgGains_nonempty W B hn) ?_⟩
  refine ⟨1, ?_⟩
  rintro r ⟨s, x, hx, rfl⟩
  rw [div_le_iff₀ hx, one_mul]
  have havg (t : ℕ) : davg (dgBlock W s x t) = davg x := by
    induction t with
    | zero => rfl
    | succ t ih => rw [dgBlock, dgAvgMix _ (hc (s+t)), ih]
  have hnorm (t : ℕ) : dnorm (dgBlock W s x t) ≤ dnorm x := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [dgBlock]
      exact (dgMixBound _ (hp (s+t)) (hr (s+t)) (hc (s+t)) _).trans ih
  have hy := dcenter_norm_le (by exact_mod_cast hn) (dgBlock W s x B)
  unfold dcenter at hy
  rw [havg B] at hy
  exact hy.trans (hnorm B)

-- Completing the square compares the two candidate B-th powers.
theorem crossQuadratic (t u J δ : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ 1-u)
    (hJ : 0 < J) (hd : 0 ≤ δ) (hd1 : δ < 1) (ht2 : t^2 = u*J) :
    t + δ ≤ Real.sqrt (1-u) ↔
      (J+1)*t ≤ Real.sqrt (J^2 + (1-δ^2)*J) - δ*J := by
  have hp : 0 < J*(J+1) := by positivity
  have he :
      J^2 + (1-δ^2)*J - ((J+1)*t + δ*J)^2 =
        J*(J+1) * (1-u-(t+δ)^2) := by
    calc
      _ = J*(J+1) * (1-u-(t+δ)^2) + (J+1)*(u*J-t^2) := by ring
      _ = _ := by rw [ht2, sub_self, mul_zero, add_zero]
  have hD : 0 ≤ J^2 + (1-δ^2)*J := by
    have hδ : δ^2 ≤ 1 := pow_le_one₀ hd hd1.le
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hδ) hJ.le)
  have hq : 0 ≤ (J+1)*t + δ*J := by positivity
  rw [le_sub_iff_add_le, Real.le_sqrt hq hD, Real.le_sqrt (add_nonneg ht hd) hu]
  refine Iff.trans sub_nonneg.symm (Iff.trans ?_ sub_nonneg)
  rw [he, mul_nonneg_iff_of_pos_left hp]

theorem crossCut (a μ J δ : ℝ) (ha : 0 < a) (hm : 0 < μ) (hJ : 0 < J)
    (hd : 0 ≤ δ) (hd1 : δ < 1) (hu : 0 ≤ 1-a*μ/(3/2)) :
    Real.sqrt (a*μ*J/(3/2)) + δ ≤ Real.sqrt (1-a*μ/(3/2)) ↔ a ≤ dgCut μ J δ := by
  let t := Real.sqrt (a*μ*J/(3/2))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = a*μ/(3/2)*J := by
    dsimp [t]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hs : 0 ≤ Real.sqrt (J^2 + (1-δ^2)*J) - δ*J := by
    apply sub_nonneg.mpr
    apply Real.le_sqrt_of_sq_le
    have hδ : 0 ≤ 1-δ^2 := sub_nonneg.mpr (pow_le_one₀ hd hd1.le)
    linarith only [mul_nonneg hδ (show 0 ≤ J^2+J by positivity)]
  have hp : 0 < μ*J*(J+1)^2 := by positivity
  have he : a*(μ*J*(J+1)^2) = (3/2)*((J+1)*t)^2 := by
    rw [mul_pow, ht2]
    ring
  rw [crossQuadratic t (a*μ/(3/2)) J δ ht hu hJ hd hd1 ht2, dgCut, le_div_iff₀ hp, he,
    mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 3/2),
    sq_le_sq₀ (show 0 ≤ (J+1)*t by positivity) hs]

theorem dgBranches (B : ℕ) (a μ J δ : ℝ) (hB : 0 < B) (ha : 0 < a) (hm : 0 < μ)
    (hJ : 0 < J) (hd : 0 ≤ δ) (hd1 : δ < 1) (ham : a*μ ≤ 1/10)
    (hstep : a ≤ (3/2)*(1-δ)^2 / (μ*J)) :
    0 < dgRate B a μ J δ ∧ dgRate B a μ J δ ≤ 1 ∧
      dgRate B a μ J δ ^ B = dgMax a μ J δ := by
  have hu : 0 < 1-a*μ/(3/2) := by linarith only [ham]
  have hcut := crossCut a μ J δ ha hm hJ hd hd1 hu.le
  unfold dgRate dgMax
  split
  next h =>
    rw [max_eq_left (hcut.mpr h)]
    refine ⟨Real.rpow_pos_of_pos hu _, Real.rpow_le_one hu.le ?_ (by positivity), ?_⟩
    · exact sub_le_self _ (by positivity)
    · have hb : (B : ℝ) ≠ 0 := by positivity
      rw [← Real.rpow_mul_natCast hu.le, Real.sqrt_eq_rpow,
        show 1 / (2 * (B : ℝ)) * B = 1 / 2 by field_simp]
  next h =>
    have ht : 0 < Real.sqrt (a*μ*J/(3/2)) + δ := by positivity
    have ht1 : Real.sqrt (a*μ*J/(3/2)) + δ ≤ 1 := by
      rw [← le_sub_iff_add_le, Real.sqrt_le_left (sub_nonneg.mpr hd1.le)]
      linarith only [(le_div_iff₀ (mul_pos hm hJ)).mp hstep]
    rw [max_eq_right (lt_of_not_ge (mt hcut.mp h)).le]
    refine ⟨Real.rpow_pos_of_pos ht _, Real.rpow_le_one ht.le ht1 (by positivity), ?_⟩
    rw [one_div, Real.rpow_inv_natCast_pow ht.le hB.ne']

-- Identify exactly where the printed bound ceases to have a base below one.
theorem dgEndpoint (B : ℕ) (a μ J δ ℓ : ℝ) (hB : 0 < B) (ha : 0 < a)
    (hm : 0 < μ) (hJ : 0 < J) (hd : δ < 1) (hl : 0 < ℓ)
    (hpow : ℓ ^ B = dgMax a μ J δ) :
    ℓ = 1 ↔ a = (3/2)*(1-δ)^2 / (μ*J) := by
  have hlt : Real.sqrt (1 - a*μ/(3/2)) < 1 := by
    apply (Real.sqrt_lt' zero_lt_one).mpr
    linarith only [mul_pos ha hm]
  have hv : dgMax a μ J δ = 1 ↔ Real.sqrt (a*μ*J/(3/2)) = 1-δ := by
    unfold dgMax
    constructor
    · intro h
      rcases le_total (Real.sqrt (1 - a*μ/(3/2))) (Real.sqrt (a*μ*J/(3/2)) + δ) with h1 | h1
      · rw [max_eq_right h1] at h
        linarith only [h]
      · rw [max_eq_left h1] at h
        exact (hlt.ne h).elim
    · intro h
      rw [h, sub_add_cancel, max_eq_right hlt.le]
  rw [← pow_eq_one_iff_of_nonneg hl.le hB.ne', hpow, hv,
    Real.sqrt_eq_iff_eq_sq (by positivity) (sub_nonneg.mpr hd.le),
    div_eq_iff (by norm_num : (3/2 : ℝ) ≠ 0), eq_div_iff (mul_pos hm hJ).ne']
  constructor <;> intro h <;> linarith only [h]

theorem dgGainStep {x ρ : ℝ} (hx : 0 < x) (hsmall : x ≤ 1/10)
    (hr : Real.sqrt (1 - x/(3/2)) ≤ ρ) :
    1 + x/4 ≤ (1 + x) * ρ^2 := by
  have hsq := (Real.sqrt_le_iff.mp hr).2
  calc
    1 + x/4 ≤ (1 + x) * (1 - x/(3/2)) := by
      nlinarith [mul_le_mul_of_nonneg_left hsmall hx.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

theorem dgGainChoice {B : ℕ} {x δ S T : ℝ}
    (hB : 0 < B) (hx : 0 < x) (hsmall : x ≤ 1/10)
    (hd : 0 ≤ δ) (hd1 : δ < 1) (hS : 0 < S) (hst : S < T) (ht : T ≤ (1-δ)^2) :
    let ρ := (max (Real.sqrt (1 - x/(3/2))) (Real.sqrt S + δ)) ^ ((B : ℝ)⁻¹)
    0 < ρ ∧ ρ < 1 ∧ δ < ρ^B ∧ 1 + x/4 ≤ (1+x)*ρ^2 ∧
      S ≤ (ρ^B - δ)^2 ∧ ρ^B ≤ max (Real.sqrt (1 - x/(3/2))) (Real.sqrt T + δ) := by
  let r := max (Real.sqrt (1 - x/(3/2))) (Real.sqrt S + δ)
  have hrδ : δ < r :=
    lt_of_lt_of_le (lt_add_of_pos_left _ (Real.sqrt_pos.mpr hS)) (le_max_right _ _)
  have hr : 0 < r := hd.trans_lt hrδ
  have hr1 : r < 1 := by
    refine max_lt ?_ ?_
    · apply (Real.sqrt_lt' zero_lt_one).mpr
      linarith
    · exact (lt_sub_iff_add_lt.mp ((Real.sqrt_lt' (sub_pos.mpr hd1)).mpr (hst.trans_le ht)))
  let ρ := r ^ ((B : ℝ)⁻¹)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hr _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hr.le hr1 (by positivity)
  have hpow : ρ^B = r := Real.rpow_inv_natCast_pow hr.le hB.ne'
  have hrρ : r ≤ ρ := hpow.ge.trans (pow_le_of_le_one hρ.le hρ1.le hB.ne')
  have hrx : Real.sqrt (1 - x/(3/2)) ≤ r := le_max_left _ _
  have hrs : Real.sqrt S + δ ≤ r := le_max_right _ _
  refine ⟨hρ, hρ1, hrδ.trans_le hpow.ge, dgGainStep hx hsmall (hrx.trans hrρ), ?_, ?_⟩
  · rw [hpow]
    exact (Real.sqrt_le_iff.mp (le_sub_iff_add_le.mpr hrs)).2
  · rw [hpow]
    exact max_le_max le_rfl (add_le_add_left (Real.sqrt_le_sqrt hst.le) _)

theorem dgStrict (n B : ℕ) (a L μ δ : ℝ) (hn : 0 < n) (hB : 0 < B)
    (ha : 0 < a) (hm : 0 < μ) (hmL : μ ≤ L) (hd : 0 ≤ δ) (hd1 : δ < 1)
    (ham : a*μ ≤ 1/10) (hstep : a ≤ (3/2)*(1-δ)^2 / (μ*dgJ n B L μ)) :
    dgGood B a L μ δ (dgRhoZero B a L μ δ) ∧
      dgRhoZero B a L μ δ ^ B ≤ dgMax a μ (dgJ n B L μ) δ := by
  have hL := hm.trans_le hmL
  have hJ : 0 < dgJ n B L μ := by unfold dgJ; positivity
  have ht : a*μ*dgJ n B L μ/(3/2) ≤ (1-δ)^2 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3/2), mul_assoc a μ, mul_comm ((1-δ)^2)]
    exact (le_div_iff₀ (mul_pos hm hJ)).mp hstep
  have hn1 : 1 ≤ Real.sqrt (n : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n from hn))
  have hk : 0 < Real.sqrt (L/μ) := by positivity
  have hfactor : 1+2*Real.sqrt (L/μ) < 1+4*Real.sqrt (n : ℝ)*Real.sqrt (L/μ) := by
    linarith [mul_le_mul_of_nonneg_right hn1 hk.le]
  have hS : 0 < 2*a*L*(B : ℝ)^2*(1+2*Real.sqrt (L/μ)) := by positivity
  have hst : 2*a*L*(B : ℝ)^2*(1+2*Real.sqrt (L/μ)) < a*μ*dgJ n B L μ/(3/2) := by
    calc
      _ < 2*a*L*(B : ℝ)^2*(1+4*Real.sqrt (n : ℝ)*Real.sqrt (L/μ)) :=
        mul_lt_mul_of_pos_left hfactor (by positivity)
      _ = _ := by unfold dgJ; field_simp
  obtain ⟨hp, hlt, hgap, hs, hg, hub⟩ :=
    dgGainChoice hB (mul_pos ha hm) ham hd hd1 hS hst ht
  exact ⟨⟨hp, hlt, hgap, hs, hg⟩, hub⟩

-- A common scale controls all three states on the initial window.
theorem InductStart {B : ℕ} {ρ D H : ℝ} (hB : 0 < B) (hr : 0 < ρ)
    (hD : 0 < D) (hH : 0 < H) (e d h : ℕ → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ k < B, e k ≤ M * ρ^k ∧
      d k ≤ D * (M * ρ^k) ∧ h k ≤ H * (M * ρ^k) := by
  let f (k : ℕ) := max (e k / ρ^k) (max (d k / (D * ρ^k)) (h k / (H * ρ^k)))
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.range B) f
    ⟨0, Finset.mem_range.mpr hB⟩
  let M := max 1 (f j)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro k hk
  have hf : f k ≤ M := (hj k (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
  obtain ⟨he, hd, hh⟩ := (show e k / ρ^k ≤ M ∧ d k / (D * ρ^k) ≤ M ∧
      h k / (H * ρ^k) ≤ M by simpa only [f, max_le_iff] using hf)
  exact ⟨(div_le_iff₀ (pow_pos hr k)).mp he,
    ((div_le_iff₀ (mul_pos hD (pow_pos hr k))).mp hd).trans_eq (mul_left_comm M D _),
    ((div_le_iff₀ (mul_pos hH (pow_pos hr k))).mp hh).trans_eq (mul_left_comm M H _)⟩

-- Bound either block recurrence by summing a constant over its B inputs.
theorem InductWindow {B s : ℕ} {δ c ρ M X Y u v : ℝ} {g : ℕ → ℝ}
    (hd : 0 ≤ δ) (hc : 0 ≤ c) (hr : 0 < ρ) (hM : 0 < M)
    (hgain : c * (B : ℝ) * Y ≤ (ρ^B - δ) * X)
    (hrec : v ≤ δ * u + c * ∑ i ∈ Finset.range B, g i)
    (hu : u ≤ X * (M * ρ^s)) (hg : ∀ i < B, g i ≤ Y * (M * ρ^s)) :
    v ≤ X * (M * ρ^(s+B)) := by
  have hsum : (∑ i ∈ Finset.range B, g i) ≤ (B : ℝ) * (Y * (M * ρ^s)) := by
    simpa only [Finset.card_range, nsmul_eq_mul] using
      (Finset.range B).sum_le_card_nsmul g (Y * (M * ρ^s))
        (fun i hi => hg i (Finset.mem_range.mp hi))
  calc
    v ≤ δ * (X * (M * ρ^s)) + c * ((B : ℝ) * (Y * (M * ρ^s))) :=
      hrec.trans (add_le_add (mul_le_mul_of_nonneg_left hu hd)
        (mul_le_mul_of_nonneg_left hsum hc))
    _ = δ * (X * (M * ρ^s)) + c * (B : ℝ) * Y * (M * ρ^s) := by ring
    _ ≤ δ * (X * (M * ρ^s)) + (ρ^B - δ) * X * (M * ρ^s) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hgain (by positivity))
    _ = X * (M * ρ^(s+B)) := by rw [pow_add]; ring

theorem InductDescent {a L μ ρ D t x y z : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hm : 0 < μ) (hr : 0 < ρ) (hD : 0 < D) (ht : 0 < t)
    (hscale : D^2 * (a * μ / 4) = a * L)
    (hstep : 1 + a * μ / 4 ≤ (1 + a * μ) * ρ^2)
    (hrec : (1 + a * μ) * z^2 ≤ y^2 + a * L * x^2)
    (hxn : 0 ≤ x) (hyn : 0 ≤ y) (hx : x ≤ t) (hy : y ≤ D * t) :
    z ≤ D * (t * ρ) := by
  apply le_of_sq_le_sq _ (by positivity)
  apply (mul_le_mul_iff_right₀ (show 0 < 1 + a * μ by positivity)).mp
  calc
    (1 + a * μ) * z^2 ≤ (D * t)^2 + a * L * t^2 := hrec.trans (by gcongr)
    _ = (1 + a * μ / 4) * (D * t)^2 := by rw [← hscale]; ring
    _ ≤ ((1 + a * μ) * ρ^2) * (D * t)^2 :=
      mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
    _ = (1 + a * μ) * (D * (t * ρ))^2 := by ring

theorem dgClose {B : ℕ} {a L μ δ ρ : ℝ} {e d q h : ℕ → ℝ}
    (hB : 0 < B) (ha : 0 < a) (hL : 0 < L) (hm : 0 < μ) (hd : 0 ≤ δ)
    (hr : dgGood B a L μ δ ρ) (hs : dgSeq B a L μ δ e d q h) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, q k ≤ C * ρ ^ k := by
  let D := 2 * Real.sqrt (L / μ)
  let H := (ρ^B - δ) / (a * (B : ℝ))
  have hp := hr.pos
  have hb : 0 < a * (B : ℝ) := mul_pos ha (by exact_mod_cast hB)
  have hD : 0 < D := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hL hm))
  have hH : 0 < H := div_pos (sub_pos.mpr hr.gap) hb
  have hscale : D^2 * (a * μ / 4) = a * L := by
    unfold D
    rw [mul_pow, Real.sq_sqrt (div_pos hL hm).le]
    field_simp
    ring
  have hxgain : a * (B : ℝ) * H ≤ (ρ^B - δ) * 1 := by
    unfold H
    rw [mul_one, mul_div_cancel₀ _ hb.ne']
  have hygain : L * (B : ℝ) * (2 * (1 + D)) ≤ (ρ^B - δ) * H := by
    unfold H
    rw [← mul_div_assoc, le_div_iff₀ hb]
    calc
      L * (B : ℝ) * (2 * (1 + D)) * (a * (B : ℝ)) =
          2*a*L*(B : ℝ)^2*(1+2*Real.sqrt (L/μ)) := by unfold D; ring
      _ ≤ (ρ^B - δ)^2 := hr.gain
      _ = (ρ^B - δ) * (ρ^B - δ) := sq _
  obtain ⟨M, hM, hinit⟩ := InductStart hB hp hD hH e d h
  have hdec {s j : ℕ} (hjs : s ≤ j) : M * ρ^j ≤ M * ρ^s :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hr.lt_one.le hjs) hM.le
  have hq (j : ℕ) (he : e j ≤ M * ρ^j) (hdi : d j ≤ D * (M * ρ^j)) :
      q j ≤ (1 + D) * (M * ρ^j) := by
    exact (hs.qle j).trans ((add_le_add hdi he).trans_eq (by ring))
  have hall (k : ℕ) : e k ≤ M * ρ^k ∧ d k ≤ D * (M * ρ^k) ∧ h k ≤ H * (M * ρ^k) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < B
      · exact hinit k hk
      obtain ⟨s, rfl⟩ : ∃ s, k = s + B := ⟨k-B, by omega⟩
      have hprev := ih s (by omega)
      have he : e (s+B) ≤ M * ρ^(s+B) := by
        have hw := InductWindow (s := s) (g := fun i => h (s+i)) hd ha.le hp hM
          hxgain (hs.windows.xstep s) (by rw [one_mul]; exact hprev.1)
          (fun i hi => (ih (s+i) (by omega)).2.2.trans
            (mul_le_mul_of_nonneg_left (hdec (by omega)) hH.le))
        simpa only [one_mul] using hw
      have hdnew : d (s+B) ≤ D * (M * ρ^(s+B)) := by
        obtain ⟨t, ht⟩ : ∃ t, s+B = t+1 := ⟨s+B-1, by omega⟩
        have hlast := ih t (by omega)
        rw [ht, pow_succ, ← mul_assoc M]
        exact InductDescent ha hL hm hp hD (by positivity) hscale hr.step
          (hs.descent t) (hs.enn t) (hs.dnn t) hlast.1 hlast.2.1
      -- The newest q is available before the newest h is needed.
      have hwq (j : ℕ) (hlo : s ≤ j) (hhi : j ≤ s+B) : q j ≤ (1 + D) * (M * ρ^s) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hdec hlo) (by positivity : 0 ≤ 1+D))
        rcases hhi.lt_or_eq with hlt | rfl
        · exact hq j (ih j hlt).1 (ih j hlt).2.1
        · exact hq _ he hdnew
      refine ⟨he, hdnew, InductWindow (s := s) (g := fun i => q (s+i+1) + q (s+i))
        hd hL.le hp hM hygain (hs.windows.ystep s) hprev.2.2 ?_⟩
      intro i hi
      exact (add_le_add (hwq (s+i+1) (by omega) (by omega))
        (hwq (s+i) (by omega) (by omega))).trans_eq (by ring)
  refine ⟨(1 + D) * M, by positivity, fun k => ?_⟩
  rw [mul_assoc]
  exact hq k (hall k).1 (hall k).2.1

theorem Dig.bounds [FiniteDimensional ℝ E] (P : Dig n E) (z : E)
    (hz : ∀ w : E, P.total z + (n : ℝ) * P.mu / 2 * ‖w-z‖^2 ≤ P.total w)
    (a : ℝ) (ha : 0 < a) (haL : a * P.Lh ≤ 1)
    (x y : ℕ → Fin n → E) (hrun : P.run a x y) :
    dgSeq P.B a P.Lh P.mu P.δ (fun k => dnorm (dcenter (x k)))
      (fun k => ddis z (x k)) (fun k => derror z (x k)) (fun k => dnorm (dcenter (y k))) := by
  refine ⟨fun _ => dnorm_nn _, fun _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _),
    fun _ => dnorm_nn _, fun _ => dnorm_nn _, fun k => dgError_le z (x k), ?_,
    P.windows (P.accum P.lift) a ha z x y hrun⟩
  exact fun k => P.descent z hz a ha haL (x k) (x (k+1)) (P.mean a x y hrun k)

theorem prove_claim_1 : claim_1 := by
  intro n E _ _ _ _ P a ha hstep
  let J := dgJ n P.B P.Lh P.mu
  let amax := (3/2)*(1-P.δ)^2 / (P.mu * J)
  let ℓ := dgRate P.B a P.mu J P.δ
  let ρ₀ := dgRhoZero P.B a P.Lh P.mu P.δ
  let ρs := dgRhoStar n P.B a P.Lh P.mu P.δ
  obtain ⟨hJ, ham, haL⟩ := P.steps a ha hstep
  obtain ⟨hl, hl1, hpow⟩ := dgBranches P.B a P.mu J P.δ P.Bpos ha P.mupos hJ
    P.deltaNN P.gap ham hstep
  have heq : ℓ = 1 ↔ a = amax :=
    dgEndpoint P.B a P.mu J P.δ ℓ P.Bpos ha P.mupos hJ P.gap hl hpow
  have hlt : ℓ < 1 ↔ a < amax :=
    ⟨fun h => lt_of_le_of_ne hstep (mt heq.mpr h.ne),
     fun h => lt_of_le_of_ne hl1 (mt heq.mp h.ne)⟩
  obtain ⟨hr, hρB⟩ := dgStrict n P.B a P.Lh P.mu P.δ P.size P.Bpos ha P.mupos
    P.mu_le P.deltaNN P.gap ham hstep
  have hρ : ρ₀ ≤ ℓ :=
    (pow_le_pow_iff_left₀ hr.pos.le hl.le P.Bpos.ne').mp (hρB.trans_eq hpow.symm)
  have hinterior (h : a < amax) : ρs = ℓ := ite_eq_right h.ne
  have hterminal (h : a = amax) : ρs = ρ₀ ∧ ρs < ℓ := by
    have hs : ρs = ρ₀ := ite_eq_left h
    exact ⟨hs, hs.trans_lt (hr.lt_one.trans_eq (heq.mpr h).symm)⟩
  have hbetween : ρ₀ ≤ ρs ∧ ρs ≤ ℓ ∧ ρs < 1 := by
    rcases hstep.lt_or_eq with h | h
    · rw [hinterior h]
      exact ⟨hρ, le_rfl, hlt.mpr h⟩
    · rw [(hterminal h).1]
      exact ⟨le_rfl, hρ, hr.lt_one⟩
  obtain ⟨hzs, hsl, hs1⟩ := hbetween
  have hs0 : 0 < ρs := hr.pos.trans_le hzs
  have his : ρs = ℓ ↔ a < amax := ⟨fun h => hlt.mp (h.symm.trans_lt hs1), hinterior⟩
  have hsgap : P.δ < ρs ^ P.B :=
    hr.gap.trans_le (pow_le_pow_left₀ hr.pos.le hzs P.B)
  obtain ⟨z, hz⟩ := P.minBound
  obtain ⟨hopt, huniq⟩ := P.unique z hz
  refine ⟨hl, hl1, hlt, heq, hr.pos, hr.lt_one, hs0, hs1, hzs, hsl, his, hterminal,
    hsgap, pow_lt_one₀ hs0.le hs1 P.Bpos.ne', P.orbit a, z, hopt, huniq, ?_⟩
  intro x y hrun
  obtain ⟨C, hC, hq⟩ := dgClose P.Bpos ha P.Lhpos P.mupos P.deltaNN hr
    (P.bounds z hz a ha haL x y hrun)
  refine ⟨dgConverges z x ρ₀ C hr.pos hr.lt_one hq, C, hC, fun k => ⟨?_, ?_, hq k⟩⟩
  · exact (hq k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.pos.le hρ k) hC.le)
  · exact (hq k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.pos.le hzs k) hC.le)

end Audit.A11422
