import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9083

open scoped BigOperators

/-- Continuous linear functional representing inner product with a gradient vector. -/
noncomputable def gradCLM {d : ℕ} (g : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i

/-- Differentiability of a scalar function on R^d with given gradient vector. -/
def HasGradAt {d : ℕ} (f : (Fin d → ℝ) → ℝ) (g : Fin d → ℝ) (x : Fin d → ℝ) : Prop :=
  HasFDerivAt f (gradCLM g) x

/-- Weighted Euclidean projection onto a feasible set F with diagonal weight vector w. -/
def IsWeightedProj {d : ℕ} (F : Set (Fin d → ℝ)) (w y u : Fin d → ℝ) : Prop :=
  u ∈ F ∧ ∀ x ∈ F, (∑ i : Fin d, w i * (u i - y i) ^ 2) ≤ ∑ i : Fin d, w i * (x i - y i) ^ 2

/-- Bounded L-infinity diameter D_inf of a feasible set F. -/
def HasBoundedInfDiam {d : ℕ} (F : Set (Fin d → ℝ)) (D_inf : ℝ) : Prop :=
  0 ≤ D_inf ∧ ∀ x ∈ F, ∀ y ∈ F, ∀ i : Fin d, |x i - y i| ≤ D_inf

/-- Standard online convex optimization problem with bounded domain and gradients. -/
def IsOnlineConvexProblem {d : ℕ} (F : Set (Fin d → ℝ)) (D_inf G_inf : ℝ)
    (f : ℕ → (Fin d → ℝ) → ℝ) (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  0 < d ∧ F.Nonempty ∧ IsClosed F ∧ Convex ℝ F ∧
  HasBoundedInfDiam F D_inf ∧ 0 ≤ G_inf ∧
  (∀ t : ℕ, 1 ≤ t → ConvexOn ℝ F (f t)) ∧
  (∀ t : ℕ, 1 ≤ t → ∀ x ∈ F, HasGradAt (f t) (grad_f t x) x) ∧
  (∀ t : ℕ, 1 ≤ t → ∀ x ∈ F, ∀ i : Fin d, |grad_f t x i| ≤ G_inf)

/-- Finite-horizon online convex optimization problem over rounds 1 .. T. -/
def IsFiniteOnlineConvexProblem {d : ℕ} (T : ℕ) (F : Set (Fin d → ℝ)) (D_inf G_inf : ℝ)
    (f : ℕ → (Fin d → ℝ) → ℝ) (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  0 < d ∧ 1 ≤ T ∧ F.Nonempty ∧ IsClosed F ∧ Convex ℝ F ∧
  HasBoundedInfDiam F D_inf ∧ 0 ≤ G_inf ∧
  (∀ t : ℕ, 1 ≤ t → t ≤ T → ConvexOn ℝ F (f t)) ∧
  (∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ x ∈ F, HasGradAt (f t) (grad_f t x) x) ∧
  (∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ x ∈ F, ∀ i : Fin d, |grad_f t x i| ≤ G_inf)

/-- Regret R_T after T rounds for iterate sequence x (1-indexed). -/
noncomputable def regret {d : ℕ} (f : ℕ → (Fin d → ℝ) → ℝ) (x : ℕ → Fin d → ℝ)
    (F : Set (Fin d → ℝ)) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.Icc 1 T, f t (x t)) - sInf ((fun y => ∑ t ∈ Finset.Icc 1 T, f t y) '' F)

/-- L2 norm of coordinate i across gradients g_1, ..., g_T. -/
noncomputable def gradCoordNorm {d : ℕ} (g : ℕ → Fin d → ℝ) (T : ℕ) (i : Fin d) : ℝ :=
  Real.sqrt (∑ t ∈ Finset.Icc 1 T, (g t i) ^ 2)

/-- Adam trajectory with constant beta_1, beta_2, step size alpha_t = alpha / sqrt(t),
    and optional denominator regularization eps >= 0 (eps = 0 for standard Adam). -/
def IsAdamRun {d : ℕ} (F : Set (Fin d → ℝ))
    (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ)
    (α β₁ β₂ ε : ℝ)
    (x g m v : ℕ → Fin d → ℝ) : Prop :=
  x 1 ∈ F ∧ m 0 = 0 ∧ v 0 = 0 ∧
  ∀ t : ℕ,
    g (t + 1) = grad_f (t + 1) (x (t + 1)) ∧
    (∀ i : Fin d, m (t + 1) i = β₁ * m t i + (1 - β₁) * g (t + 1) i) ∧
    (∀ i : Fin d, v (t + 1) i = β₂ * v t i + (1 - β₂) * (g (t + 1) i) ^ 2) ∧
    (∀ i : Fin d, 0 < v (t + 1) i + ε) ∧
    IsWeightedProj F
      (fun i => Real.sqrt (v (t + 1) i + ε))
      (fun i => x (t + 1) i -
        (α / Real.sqrt ((t + 1 : ℕ) : ℝ)) * m (t + 1) i / Real.sqrt (v (t + 1) i + ε))
      (x (t + 2))

/-- AMSGrad trajectory (Algorithm 2) over T rounds with alpha_t = alpha / sqrt(t). -/
def IsAMSGradRun {d : ℕ} (T : ℕ) (F : Set (Fin d → ℝ))
    (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ)
    (α β₂ : ℝ) (β₁_seq : ℕ → ℝ)
    (x g m v v_hat : ℕ → Fin d → ℝ) : Prop :=
  x 1 ∈ F ∧ m 0 = 0 ∧ v 0 = 0 ∧ v_hat 0 = 0 ∧
  ∀ t : ℕ, t < T →
    g (t + 1) = grad_f (t + 1) (x (t + 1)) ∧
    (∀ i : Fin d, m (t + 1) i = β₁_seq (t + 1) * m t i + (1 - β₁_seq (t + 1)) * g (t + 1) i) ∧
    (∀ i : Fin d, v (t + 1) i = β₂ * v t i + (1 - β₂) * (g (t + 1) i) ^ 2) ∧
    (∀ i : Fin d, v_hat (t + 1) i = max (v_hat t i) (v (t + 1) i)) ∧
    (∀ i : Fin d, 0 < v_hat (t + 1) i) ∧
    IsWeightedProj F
      (fun i => Real.sqrt (v_hat (t + 1) i))
      (fun i => x (t + 1) i -
        (α / Real.sqrt ((t + 1 : ℕ) : ℝ)) * m (t + 1) i / Real.sqrt (v_hat (t + 1) i))
      (x (t + 2))

/-- AdamNC trajectory (Algorithm 3) over T rounds with alpha_t = alpha / sqrt(t). -/
def IsAdamNCRun {d : ℕ} (T : ℕ) (F : Set (Fin d → ℝ))
    (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ)
    (α : ℝ) (β₁_seq β₂_seq : ℕ → ℝ)
    (x g m v : ℕ → Fin d → ℝ) : Prop :=
  x 1 ∈ F ∧ m 0 = 0 ∧ v 0 = 0 ∧
  ∀ t : ℕ, t < T →
    g (t + 1) = grad_f (t + 1) (x (t + 1)) ∧
    (∀ i : Fin d, m (t + 1) i = β₁_seq (t + 1) * m t i + (1 - β₁_seq (t + 1)) * g (t + 1) i) ∧
    (∀ i : Fin d, v (t + 1) i = β₂_seq (t + 1) * v t i + (1 - β₂_seq (t + 1)) * (g (t + 1) i) ^ 2) ∧
    (∀ i : Fin d, 0 < v (t + 1) i) ∧
    IsWeightedProj F
      (fun i => Real.sqrt (v (t + 1) i))
      (fun i => x (t + 1) i -
        (α / Real.sqrt ((t + 1 : ℕ) : ℝ)) * m (t + 1) i / Real.sqrt (v (t + 1) i))
      (x (t + 2))

/-- Exact finite expectation of the Adam step Delta_t in the 1D i.i.d. Bernoulli(p) model
    of Appendix Section 3 (Lemma 1), where g_j = C with prob p = (1 + delta)/(C + 1) and -1 otherwise. -/
noncomputable def bernoulliAdamM (β₁ C : ℝ) : (t : ℕ) → (Fin t → Bool) → ℝ
  | 0, _ => 0
  | t + 1, ω =>
      let g_last : ℝ := if ω (Fin.last t) then C else -1
      β₁ * bernoulliAdamM β₁ C t (fun j => ω j.castSucc) + (1 - β₁) * g_last

noncomputable def bernoulliAdamV (β₂ C : ℝ) : (t : ℕ) → (Fin t → Bool) → ℝ
  | 0, _ => 0
  | t + 1, ω =>
      let g_last : ℝ := if ω (Fin.last t) then C else -1
      β₂ * bernoulliAdamV β₂ C t (fun j => ω j.castSucc) + (1 - β₂) * g_last ^ 2

noncomputable def bernoulliProb (p : ℝ) {t : ℕ} (ω : Fin t → Bool) : ℝ :=
  ∏ j : Fin t, if ω j then p else 1 - p

noncomputable def expectedAdamDelta (β₁ β₂ δ C α_t : ℝ) (t : ℕ) : ℝ :=
  let p := (1 + δ) / (C + 1)
  match t with
  | 0 => 0
  | k + 1 =>
      ∑ ω : Fin (k + 1) → Bool,
        bernoulliProb p ω *
          (-(α_t * bernoulliAdamM β₁ C (k + 1) ω) /
            Real.sqrt (bernoulliAdamV β₂ C (k + 1) ω))

/-- Theorem 1: There is an online convex optimization problem where Adam has
    non-zero average regret, i.e., R_T / T does not tend to 0 as T -> infty. -/
def claim_1 : Prop :=
  ∃ (d : ℕ) (F : Set (Fin d → ℝ)) (D_inf G_inf : ℝ)
    (f : ℕ → (Fin d → ℝ) → ℝ) (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ)
    (α β₁ β₂ : ℝ) (x g m v : ℕ → Fin d → ℝ),
    IsOnlineConvexProblem F D_inf G_inf f grad_f ∧
    0 < α ∧ 0 ≤ β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ β₁ < Real.sqrt β₂ ∧
    IsAdamRun F grad_f α β₁ β₂ 0 x g m v ∧
    ¬ Filter.Tendsto (fun T : ℕ => regret f x F T / (T : ℝ)) Filter.atTop (nhds 0)

/-- Theorem 2: For any constant beta_1, beta_2 in [0, 1) with beta_1 < sqrt(beta_2),
    there is an online convex optimization problem where Adam has non-zero average regret. -/
def claim_2 : Prop :=
  ∀ β₁ β₂ : ℝ, 0 ≤ β₁ → β₁ < 1 → 0 ≤ β₂ → β₂ < 1 → β₁ < Real.sqrt β₂ →
    ∃ (d : ℕ) (F : Set (Fin d → ℝ)) (D_inf G_inf : ℝ)
      (f : ℕ → (Fin d → ℝ) → ℝ) (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ),
      IsOnlineConvexProblem F D_inf G_inf f grad_f ∧
      ∀ (α : ℝ) (x g m v : ℕ → Fin d → ℝ),
        0 < α → IsAdamRun F grad_f α β₁ β₂ 0 x g m v →
        ¬ Filter.Tendsto (fun T : ℕ => regret f x F T / (T : ℝ)) Filter.atTop (nhds 0)

/-- Theorem 3: For any constant beta_1, beta_2 in [0, 1) with beta_1 < sqrt(beta_2),
    there is a stochastic convex optimization problem for which Adam does not converge
    to the optimal solution (in expected objective value). -/
def claim_3 : Prop :=
  ∀ β₁ β₂ : ℝ, 0 ≤ β₁ → β₁ < 1 → 0 ≤ β₂ → β₂ < 1 → β₁ < Real.sqrt β₂ →
    ∃ (d : ℕ) (F : Set (Fin d → ℝ)) (D_inf G_inf α : ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (Z : ℕ → Ω → Bool) (loss : Bool → (Fin d → ℝ) → ℝ)
      (grad_loss : Bool → (Fin d → ℝ) → Fin d → ℝ)
      (x g m v : Ω → ℕ → Fin d → ℝ),
      MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ t : ℕ, 1 ≤ t → Measurable (Z t)) ∧
      ProbabilityTheory.iIndepFun Z μ ∧
      (∀ t : ℕ, 1 ≤ t → ProbabilityTheory.IdentDistrib (Z t) (Z 1) μ μ) ∧
      0 < d ∧ 0 < α ∧ F.Nonempty ∧ IsClosed F ∧ Convex ℝ F ∧
      HasBoundedInfDiam F D_inf ∧ 0 ≤ G_inf ∧
      (∀ b : Bool, ConvexOn ℝ F (loss b)) ∧
      (∀ b : Bool, ∀ y ∈ F, HasGradAt (loss b) (grad_loss b y) y) ∧
      (∀ b : Bool, ∀ y ∈ F, ∀ i : Fin d, |grad_loss b y i| ≤ G_inf) ∧
      (∀ ω : Ω, IsAdamRun F (fun t y => grad_loss (Z t ω) y) α β₁ β₂ 0
        (x ω) (g ω) (m ω) (v ω)) ∧
      let expObj : (Fin d → ℝ) → ℝ := fun y => ∫ ω, loss (Z 1 ω) y ∂μ
      (∀ t : ℕ, 1 ≤ t → MeasureTheory.Integrable (fun ω => expObj (x ω t)) μ) ∧
      ¬ Filter.Tendsto (fun t : ℕ => ∫ ω, expObj (x ω (t + 1)) ∂μ) Filter.atTop
          (nhds (sInf (expObj '' F)))

/-- Theorem 4: Regret bound for AMSGrad (Algorithm 2). -/
def claim_4 : Prop :=
  ∀ (d T : ℕ) (F : Set (Fin d → ℝ)) (D_inf G_inf α β₁ β₂ : ℝ) (β₁_seq : ℕ → ℝ)
    (f : ℕ → (Fin d → ℝ) → ℝ) (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ)
    (x g m v v_hat : ℕ → Fin d → ℝ),
    IsFiniteOnlineConvexProblem T F D_inf G_inf f grad_f →
    0 < α → 0 ≤ β₁ → β₁ < 1 → 0 < β₂ → β₂ < 1 →
    β₁_seq 1 = β₁ →
    (∀ t : ℕ, 1 ≤ t → t ≤ T → 0 ≤ β₁_seq t ∧ β₁_seq t ≤ β₁) →
    β₁ / Real.sqrt β₂ < 1 →
    IsAMSGradRun T F grad_f α β₂ β₁_seq x g m v v_hat →
    let γ := β₁ / Real.sqrt β₂
    regret f x F T ≤
      (D_inf ^ 2 * Real.sqrt (T : ℝ)) / (α * (1 - β₁)) *
        (∑ i : Fin d, Real.sqrt (v_hat T i)) +
      (D_inf ^ 2 / (1 - β₁) ^ 2) *
        (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          β₁_seq t * Real.sqrt (v_hat t i) / (α / Real.sqrt (t : ℝ))) +
      (α * Real.sqrt (1 + Real.log (T : ℝ))) /
        ((1 - β₁) ^ 2 * (1 - γ) * Real.sqrt (1 - β₂)) *
        (∑ i : Fin d, gradCoordNorm g T i)

/-- Corollary 1: AMSGrad regret bound with exponentially decaying beta_{1t} = beta_1 * lam^(t - 1),
    written verbatim as printed in the paper. -/
def claim_5 : Prop :=
  ∀ (d T : ℕ) (F : Set (Fin d → ℝ)) (D_inf G_inf α β₁ β₂ lam : ℝ) (β₁_seq : ℕ → ℝ)
    (f : ℕ → (Fin d → ℝ) → ℝ) (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ)
    (x g m v v_hat : ℕ → Fin d → ℝ),
    IsFiniteOnlineConvexProblem T F D_inf G_inf f grad_f →
    0 < α → 0 ≤ β₁ → β₁ < 1 → 0 < β₂ → β₂ < 1 →
    0 ≤ lam → lam < 1 →
    (∀ t : ℕ, t < T → β₁_seq (t + 1) = β₁ * lam ^ t) →
    β₁ / Real.sqrt β₂ < 1 →
    IsAMSGradRun T F grad_f α β₂ β₁_seq x g m v v_hat →
    let γ := β₁ / Real.sqrt β₂
    regret f x F T ≤
      (D_inf ^ 2 * Real.sqrt (T : ℝ)) / (α * (1 - β₁)) *
        (∑ i : Fin d, Real.sqrt (v_hat T i)) +
      (β₁ * D_inf ^ 2 * G_inf) / ((1 - β₁) ^ 2 * (1 - lam) ^ 2) +
      (α * Real.sqrt (1 + Real.log (T : ℝ))) /
        ((1 - β₁) ^ 2 * (1 - γ) * Real.sqrt (1 - β₂)) *
        (∑ i : Fin d, gradCoordNorm g T i)

/-- Theorem 5: Regret bound for AdamNC (Algorithm 3), written verbatim as printed
    including 1 / alpha_T in Condition 1. -/
def claim_6 : Prop :=
  ∀ (d T : ℕ) (F : Set (Fin d → ℝ)) (D_inf G_inf α β₁ ζ : ℝ) (β₁_seq β₂_seq : ℕ → ℝ)
    (f : ℕ → (Fin d → ℝ) → ℝ) (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ)
    (x g m v : ℕ → Fin d → ℝ),
    IsFiniteOnlineConvexProblem T F D_inf G_inf f grad_f →
    0 < α → 0 ≤ β₁ → β₁ < 1 → 0 < ζ →
    β₁_seq 1 = β₁ →
    (∀ t : ℕ, 1 ≤ t → t ≤ T → 0 ≤ β₁_seq t ∧ β₁_seq t ≤ β₁) →
    (∀ t : ℕ, 1 ≤ t → t ≤ T → 0 ≤ β₂_seq t ∧ β₂_seq t < 1) →
    IsAdamNCRun T F grad_f α β₁_seq β₂_seq x g m v →
    (∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ i : Fin d,
      (1 / (α / Real.sqrt (T : ℝ))) *
        Real.sqrt (∑ j ∈ Finset.Icc 1 t,
          (∏ l ∈ Finset.Icc (j + 1) t, β₂_seq l) * (1 - β₂_seq j) * (g j i) ^ 2) ≥
      (1 / ζ) * Real.sqrt (∑ j ∈ Finset.Icc 1 t, (g j i) ^ 2)) →
    (∀ t : ℕ, 1 ≤ t → t < T → ∀ i : Fin d,
      Real.sqrt (v (t + 1) i) / (α / Real.sqrt ((t + 1 : ℕ) : ℝ)) ≥
      Real.sqrt (v t i) / (α / Real.sqrt (t : ℝ))) →
    regret f x F T ≤
      (D_inf ^ 2 / (2 * α * (1 - β₁))) *
        (∑ i : Fin d, Real.sqrt (T : ℝ) * Real.sqrt (v T i)) +
      (D_inf ^ 2 / (1 - β₁) ^ 2) *
        (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          β₁_seq t * Real.sqrt (v t i) / (α / Real.sqrt (t : ℝ))) +
      (2 * ζ / (1 - β₁) ^ 3) * (∑ i : Fin d, gradCoordNorm g T i)

/-- Corollary 2: AdamNC regret bound with beta_{1t} = beta_1 * lam^(t - 1) and
    beta_{2t} = 1 - 1 / t, written verbatim as printed in the paper. -/
def claim_7 : Prop :=
  ∀ (d T : ℕ) (F : Set (Fin d → ℝ)) (D_inf G_inf α β₁ lam ζ : ℝ) (β₁_seq β₂_seq : ℕ → ℝ)
    (f : ℕ → (Fin d → ℝ) → ℝ) (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ)
    (x g m v : ℕ → Fin d → ℝ),
    IsFiniteOnlineConvexProblem T F D_inf G_inf f grad_f →
    0 < α → 0 ≤ β₁ → β₁ < 1 → 0 ≤ lam → lam < 1 → 0 < ζ →
    (∀ t : ℕ, t < T → β₁_seq (t + 1) = β₁ * lam ^ t) →
    (∀ t : ℕ, t < T → β₂_seq (t + 1) = 1 - 1 / ((t + 1 : ℕ) : ℝ)) →
    IsAdamNCRun T F grad_f α β₁_seq β₂_seq x g m v →
    (∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ i : Fin d,
      (1 / (α / Real.sqrt (T : ℝ))) *
        Real.sqrt (∑ j ∈ Finset.Icc 1 t,
          (∏ l ∈ Finset.Icc (j + 1) t, β₂_seq l) * (1 - β₂_seq j) * (g j i) ^ 2) ≥
      (1 / ζ) * Real.sqrt (∑ j ∈ Finset.Icc 1 t, (g j i) ^ 2)) →
    regret f x F T ≤
      (D_inf ^ 2 / (2 * α * (1 - β₁))) * (∑ i : Fin d, gradCoordNorm g T i) +
      (β₁ * D_inf ^ 2 * G_inf) / ((1 - β₁) ^ 2 * (1 - lam) ^ 2) +
      (2 * ζ / (1 - β₁) ^ 3) * (∑ i : Fin d, gradCoordNorm g T i)

/-- Lemma 1 (Appendix, Proof of Theorem 3): In the 1D i.i.d. stochastic example,
    for sufficiently large C depending on beta_1, beta_2, delta, E[Delta_t] >= 0. -/
def claim_8 : Prop :=
  ∀ β₁ β₂ δ : ℝ, 0 ≤ β₁ → β₁ < 1 → 0 ≤ β₂ → β₂ < 1 → β₁ < Real.sqrt β₂ → 0 < δ →
    ∃ C₀ : ℝ, δ < C₀ ∧
      ∀ C : ℝ, C₀ ≤ C →
        ∀ (t : ℕ) (α_t : ℝ), 1 ≤ t → 0 < α_t →
          0 ≤ expectedAdamDelta β₁ β₂ δ C α_t t

/-- Lemma 2 (Appendix, Proof of Theorem 4): Intermediate squared-momentum bound for AMSGrad. -/
def claim_9 : Prop :=
  ∀ (d T : ℕ) (F : Set (Fin d → ℝ)) (D_inf G_inf α β₁ β₂ : ℝ) (β₁_seq : ℕ → ℝ)
    (f : ℕ → (Fin d → ℝ) → ℝ) (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ)
    (x g m v v_hat : ℕ → Fin d → ℝ),
    IsFiniteOnlineConvexProblem T F D_inf G_inf f grad_f →
    0 < α → 0 ≤ β₁ → β₁ < 1 → 0 < β₂ → β₂ < 1 →
    β₁_seq 1 = β₁ →
    (∀ t : ℕ, 1 ≤ t → t ≤ T → 0 ≤ β₁_seq t ∧ β₁_seq t ≤ β₁) →
    β₁ / Real.sqrt β₂ < 1 →
    IsAMSGradRun T F grad_f α β₂ β₁_seq x g m v v_hat →
    let γ := β₁ / Real.sqrt β₂
    (∑ t ∈ Finset.Icc 1 T,
      (α / Real.sqrt (t : ℝ)) * (∑ i : Fin d, (m t i) ^ 2 / Real.sqrt (v_hat t i))) ≤
    (α * Real.sqrt (1 + Real.log (T : ℝ))) /
      ((1 - β₁) * (1 - γ) * Real.sqrt (1 - β₂)) *
      (∑ i : Fin d, gradCoordNorm g T i)

/-- Lemma 3 (Appendix, Proof of Theorem 5): Intermediate squared-momentum bound for AdamNC. -/
def claim_10 : Prop :=
  ∀ (d T : ℕ) (F : Set (Fin d → ℝ)) (D_inf G_inf α β₁ ζ : ℝ) (β₁_seq β₂_seq : ℕ → ℝ)
    (f : ℕ → (Fin d → ℝ) → ℝ) (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ)
    (x g m v : ℕ → Fin d → ℝ),
    IsFiniteOnlineConvexProblem T F D_inf G_inf f grad_f →
    0 < α → 0 ≤ β₁ → β₁ < 1 → 0 < ζ →
    β₁_seq 1 = β₁ →
    (∀ t : ℕ, 1 ≤ t → t ≤ T → 0 ≤ β₁_seq t ∧ β₁_seq t ≤ β₁) →
    (∀ t : ℕ, 1 ≤ t → t ≤ T → 0 ≤ β₂_seq t ∧ β₂_seq t < 1) →
    IsAdamNCRun T F grad_f α β₁_seq β₂_seq x g m v →
    (∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ i : Fin d,
      (1 / (α / Real.sqrt (T : ℝ))) *
        Real.sqrt (∑ j ∈ Finset.Icc 1 t,
          (∏ l ∈ Finset.Icc (j + 1) t, β₂_seq l) * (1 - β₂_seq j) * (g j i) ^ 2) ≥
      (1 / ζ) * Real.sqrt (∑ j ∈ Finset.Icc 1 t, (g j i) ^ 2)) →
    (∀ t : ℕ, 1 ≤ t → t < T → ∀ i : Fin d,
      Real.sqrt (v (t + 1) i) / (α / Real.sqrt ((t + 1 : ℕ) : ℝ)) ≥
      Real.sqrt (v t i) / (α / Real.sqrt (t : ℝ))) →
    (∑ t ∈ Finset.Icc 1 T,
      (α / Real.sqrt (t : ℝ)) * (∑ i : Fin d, (m t i) ^ 2 / Real.sqrt (v t i))) ≤
    (2 * ζ / (1 - β₁) ^ 2) * (∑ i : Fin d, gradCoordNorm g T i)

/-- Theorem 6 (Appendix): For any eps > 0, modified Adam with sqrt(V_t + eps * I) can still
    have non-zero average regret on a bounded convex problem with bounded gradients. -/
def claim_11 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (d : ℕ) (F : Set (Fin d → ℝ)) (D_inf G_inf : ℝ)
      (f : ℕ → (Fin d → ℝ) → ℝ) (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ)
      (α β₁ β₂ : ℝ) (x g m v : ℕ → Fin d → ℝ),
      IsOnlineConvexProblem F D_inf G_inf f grad_f ∧
      0 < α ∧ 0 ≤ β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧
      β₁ < Real.sqrt β₂ ∧ β₁ ^ 2 / Real.sqrt β₂ < 1 ∧
      IsAdamRun F grad_f α β₁ β₂ ε x g m v ∧
      ¬ Filter.Tendsto (fun T : ℕ => regret f x F T / (T : ℝ)) Filter.atTop (nhds 0)

/-- Lemma 6 (Appendix): 1D interval projection lower bound when increments switch from <= 0 to > 0. -/
def claim_12 : Prop :=
  ∀ (T : ℕ) (a b : ℝ) (y δ : ℕ → ℝ),
    1 ≤ T → a ≤ y 1 → y 1 ≤ b →
    (∀ t : ℕ, 1 ≤ t → t ≤ T → y (t + 1) = max a (min b (y t + δ t))) →
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ T ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ i → δ j ≤ 0) ∧
      (∀ j : ℕ, i < j → j ≤ T → 0 < δ j)) →
    min b (y 1 + ∑ j ∈ Finset.Icc 1 T, δ j) ≤ y (T + 1)

end Audit.A9083
