import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6738

-- ============================================================================
-- Part 1: Canonical definitions for Bickel-Ritov-Tsybakov (arXiv:0801.1095v3)
-- ============================================================================

noncomputable def l1Norm {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  ∑ j : Fin M, |x j|

noncomputable def l2NormSq {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  ∑ j : Fin M, (x j) ^ 2

noncomputable def l2Norm {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  Real.sqrt (l2NormSq x)

noncomputable def lpNormPow {M : ℕ} (p : ℝ) (x : Fin M → ℝ) : ℝ :=
  ∑ j : Fin M, |x j| ^ p

noncomputable def linfNorm {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  sSup (insert (0 : ℝ) (Set.range fun j : Fin M => |x j|))

noncomputable def support {M : ℕ} (x : Fin M → ℝ) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter (fun j => x j ≠ 0)

noncomputable def sparsity {M : ℕ} (x : Fin M → ℝ) : ℕ :=
  (support x).card

noncomputable def restrictVec {M : ℕ} (J : Finset (Fin M)) (x : Fin M → ℝ) : Fin M → ℝ := by
  classical
  exact fun j => if j ∈ J then x j else 0

noncomputable def empNormSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (v i) ^ 2) / (n : ℝ)

noncomputable def empNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (empNormSq v)

noncomputable def colNorm {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (j : Fin M) : ℝ :=
  empNorm (fun i => X i j)

noncomputable def fMax {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) : ℝ :=
  sSup (insert (0 : ℝ) (Set.range (colNorm X)))

noncomputable def fMin {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) : ℝ :=
  sInf (Set.range (colNorm X))

noncomputable def quadForm {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (x : Fin M → ℝ) : ℝ :=
  empNormSq (X.mulVec x)

noncomputable def phiMax {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) : ℝ :=
  sSup (insert (0 : ℝ) { t : ℝ | ∃ x : Fin M → ℝ, x ≠ 0 ∧ t = quadForm X x / l2NormSq x })

noncomputable def phiMinK {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (u : ℕ) : ℝ :=
  sInf { t : ℝ | ∃ x : Fin M → ℝ, 1 ≤ sparsity x ∧ sparsity x ≤ u ∧ t = quadForm X x / l2NormSq x }

noncomputable def phiMaxK {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (u : ℕ) : ℝ :=
  sSup (insert (0 : ℝ) { t : ℝ | ∃ x : Fin M → ℝ, 1 ≤ sparsity x ∧ sparsity x ≤ u ∧ t = quadForm X x / l2NormSq x })

noncomputable def thetaCorr {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (m₁ m₂ : ℕ) : ℝ :=
  sSup (insert (0 : ℝ) { t : ℝ |
    ∃ (I₁ I₂ : Finset (Fin M)) (c₁ c₂ : Fin M → ℝ),
      Disjoint I₁ I₂ ∧ I₁.card ≤ m₁ ∧ I₂.card ≤ m₂ ∧
      support c₁ ⊆ I₁ ∧ support c₂ ⊆ I₂ ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      t = dotProduct (X.mulVec c₁) (X.mulVec c₂) / ((n : ℝ) * l2Norm c₁ * l2Norm c₂) })

def IsTopOutside {M : ℕ} (J₀ J₁ : Finset (Fin M)) (m : ℕ) (δ : Fin M → ℝ) : Prop :=
  Disjoint J₀ J₁ ∧ J₁.card = min m (M - J₀.card) ∧
    ∀ j ∈ J₁, ∀ k : Fin M, k ∉ J₀ ∪ J₁ → |δ k| ≤ |δ j|

noncomputable def kappaRE {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (s c₀ : ℝ) : ℝ :=
  sInf { t : ℝ |
    ∃ (J₀ : Finset (Fin M)) (δ : Fin M → ℝ),
      (J₀.card : ℝ) ≤ s ∧ δ ≠ 0 ∧
      l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ) ∧
      t = empNorm (X.mulVec δ) / l2Norm (restrictVec J₀ δ) }

noncomputable def kappaREm {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (s m : ℕ) (c₀ : ℝ) : ℝ :=
  sInf { t : ℝ |
    ∃ (J₀ J₁ : Finset (Fin M)) (δ : Fin M → ℝ),
      J₀.card ≤ s ∧ IsTopOutside J₀ J₁ m δ ∧ δ ≠ 0 ∧
      l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ) ∧
      t = empNorm (X.mulVec δ) / l2Norm (restrictVec (J₀ ∪ J₁) δ) }

def AssumpRE {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (s c₀ : ℝ) : Prop :=
  0 < kappaRE X s c₀

def AssumpREm {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (s m : ℕ) (c₀ : ℝ) : Prop :=
  0 < kappaREm X s m c₀

noncomputable def kappa1 {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (s : ℕ) (c₀ : ℝ) : ℝ :=
  Real.sqrt (phiMinK X (2 * s)) * (1 - c₀ * thetaCorr X s (2 * s) / phiMinK X (2 * s))

noncomputable def kappa2 {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (s m : ℕ) (c₀ : ℝ) : ℝ :=
  Real.sqrt (phiMinK X (s + m)) *
    (1 - c₀ * Real.sqrt ((s : ℝ) * phiMaxK X m / ((m : ℝ) * phiMinK X (s + m))))

noncomputable def colSpanSubmodule {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (J : Finset (Fin M)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ ((fun j : Fin M => WithLp.toLp 2 (fun i : Fin n => X i j)) '' (J : Set (Fin M)))

noncomputable def projColSpanNorm {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ)
    (J : Finset (Fin M)) (v : Fin n → ℝ) : ℝ :=
  ‖(Submodule.orthogonalProjectionOnto (colSpanSubmodule X J) (WithLp.toLp 2 v) :
      EuclideanSpace ℝ (Fin n))‖

def LambdaSet {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (s : ℕ) (γ c₀ : ℝ) : Set (Fin M → ℝ) :=
  { β : Fin M → ℝ |
    sparsity β ≤ s ∧
    ∀ δ : Fin M → ℝ, δ ≠ 0 →
      l1Norm (restrictVec (support β)ᶜ δ) ≤ c₀ * l1Norm (restrictVec (support β) δ) →
      γ * l2Norm (restrictVec (support β) δ) ≤ empNorm (X.mulVec δ) }

noncomputable def lassoObj {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (y : Fin n → ℝ)
    (r : ℝ) (β : Fin M → ℝ) : ℝ :=
  empNormSq (y - X.mulVec β) + 2 * r * ∑ j : Fin M, colNorm X j * |β j|

def IsLassoSol {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (y : Fin n → ℝ)
    (r : ℝ) (βL : Fin M → ℝ) : Prop :=
  ∀ β : Fin M → ℝ, lassoObj X y r βL ≤ lassoObj X y r β

def InDantzigSet {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (y : Fin n → ℝ)
    (r : ℝ) (β : Fin M → ℝ) : Prop :=
  ∀ j : Fin M, |dotProduct (fun i => X i j) (y - X.mulVec β) / ((n : ℝ) * colNorm X j)| ≤ r

def IsDantzigSol {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (y : Fin n → ℝ)
    (r : ℝ) (βD : Fin M → ℝ) : Prop :=
  InDantzigSet X y r βD ∧ ∀ β : Fin M → ℝ, InDantzigSet X y r β → l1Norm βD ≤ l1Norm β

def IsIIDGaussian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (σ : ℝ) (W : Fin n → Ω → ℝ) : Prop :=
  ProbabilityTheory.iIndepFun W μ ∧
  ∀ i : Fin n, ProbabilityTheory.HasLaw (W i) (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ

noncomputable def lassoR (n M : ℕ) (A σ : ℝ) : ℝ :=
  A * σ * Real.sqrt (Real.log (M : ℝ) / (n : ℝ))

-- ============================================================================
-- Part 2: Formal statements of all 12 numbered results of arXiv:0801.1095v3
-- ============================================================================

-- Lemma 4.1
def claim_1 : Prop :=
  ∀ (n M s : ℕ) (c₀ : ℝ) (X : Matrix (Fin n) (Fin M) ℝ),
    1 ≤ n → 1 ≤ s → 2 * s ≤ M → 0 < c₀ →
    ((c₀ * thetaCorr X s (2 * s) < phiMinK X (2 * s) →
        0 < kappa1 X s c₀ ∧
        kappa1 X s c₀ ≤ kappaREm X s s c₀ ∧
        kappaREm X s s c₀ ≤ kappaRE X (s : ℝ) c₀ ∧
        ∀ (J₀ J₁ : Finset (Fin M)) (δ : Fin M → ℝ),
          J₀.card ≤ s → IsTopOutside J₀ J₁ s δ →
          l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ) →
          kappa1 X s c₀ * l2Norm (restrictVec (J₀ ∪ J₁) δ) ≤
            projColSpanNorm X (J₀ ∪ J₁) (X.mulVec δ) / Real.sqrt (n : ℝ)) ∧
     (∀ m : ℕ, s ≤ m → s + m ≤ M →
        c₀ ^ 2 * (s : ℝ) * phiMaxK X m < (m : ℝ) * phiMinK X (s + m) →
        0 < kappa2 X s m c₀ ∧
        kappa2 X s m c₀ ≤ kappaREm X s m c₀ ∧
        kappaREm X s m c₀ ≤ kappaRE X (s : ℝ) c₀ ∧
        ∀ (J₀ J₁ : Finset (Fin M)) (δ : Fin M → ℝ),
          J₀.card ≤ s → IsTopOutside J₀ J₁ m δ →
          l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ) →
          kappa2 X s m c₀ * l2Norm (restrictVec (J₀ ∪ J₁) δ) ≤
            projColSpanNorm X (J₀ ∪ J₁) (X.mulVec δ) / Real.sqrt (n : ℝ)))

-- Theorem 5.1
def claim_2 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (n M s : ℕ) (σ A : ℝ) (X : Matrix (Fin n) (Fin M) ℝ) (f : Fin n → ℝ)
    (W : Fin n → Ω → ℝ) (βL βD : Ω → Fin M → ℝ),
    1 ≤ n → 2 ≤ M → 1 ≤ s → s ≤ M → 0 < σ → 2 * Real.sqrt 2 < A →
    (∀ j : Fin M, 0 < colNorm X j) →
    IsIIDGaussian μ σ W →
    AssumpRE X (s : ℝ) 1 →
    (∀ ω, IsLassoSol X (f + fun i => W i ω) (lassoR n M A σ) (βL ω)) →
    (∀ ω, IsDantzigSol X (f + fun i => W i ω) (lassoR n M A σ) (βD ω)) →
    1 - (M : ℝ) ^ (1 - A ^ 2 / 8) ≤
      μ.real { ω | sparsity (βL ω) ≤ s →
        |empNormSq (X.mulVec (βD ω) - f) - empNormSq (X.mulVec (βL ω) - f)| ≤
          16 * A ^ 2 * ((sparsity (βL ω) : ℝ) * σ ^ 2 / (n : ℝ)) *
            ((fMax X) ^ 2 / (kappaRE X (s : ℝ) 1) ^ 2) * Real.log (M : ℝ) }

-- Theorem 5.2
def claim_3 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (n M s : ℕ) (σ A : ℝ) (X : Matrix (Fin n) (Fin M) ℝ) (f : Fin n → ℝ)
    (W : Fin n → Ω → ℝ) (βL βD : Ω → Fin M → ℝ),
    1 ≤ n → 2 ≤ M → 1 ≤ s → s ≤ M → 0 < σ → 2 * Real.sqrt 2 < A →
    (∀ j : Fin M, colNorm X j = 1) →
    IsIIDGaussian μ σ W →
    AssumpRE X (s : ℝ) 5 →
    (∀ ω, IsLassoSol X (f + fun i => W i ω) (lassoR n M A σ) (βL ω)) →
    (∀ ω, IsDantzigSol X (f + fun i => W i ω) (lassoR n M A σ) (βD ω)) →
    1 - (M : ℝ) ^ (1 - A ^ 2 / 8) ≤
      μ.real { ω | sparsity (βD ω) ≤ s →
        empNormSq (X.mulVec (βL ω) - f) ≤
          10 * empNormSq (X.mulVec (βD ω) - f) +
          81 * A ^ 2 * ((sparsity (βD ω) : ℝ) * σ ^ 2 / (n : ℝ)) *
            (Real.log (M : ℝ) / (kappaRE X (s : ℝ) 5) ^ 2) }

-- Theorem 6.1
def claim_4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
      (n M s : ℕ) (σ A : ℝ) (X : Matrix (Fin n) (Fin M) ℝ) (f : Fin n → ℝ)
      (W : Fin n → Ω → ℝ) (βL : Ω → Fin M → ℝ),
      1 ≤ n → 2 ≤ M → 1 ≤ s → s ≤ M → 0 < σ → 2 * Real.sqrt 2 < A →
      (∀ j : Fin M, 0 < colNorm X j) →
      IsIIDGaussian μ σ W →
      AssumpRE X (s : ℝ) ((3 + 4 / ε) * fMax X / fMin X) →
      (∀ ω, IsLassoSol X (f + fun i => W i ω) (lassoR n M A σ) (βL ω)) →
      1 - (M : ℝ) ^ (1 - A ^ 2 / 8) ≤
        μ.real { ω |
          empNormSq (X.mulVec (βL ω) - f) ≤
            (1 + ε) * sInf { t : ℝ | ∃ β : Fin M → ℝ, sparsity β ≤ s ∧
              t = empNormSq (X.mulVec β - f) +
                (C * (fMax X) ^ 2 * A ^ 2 * σ ^ 2 /
                  (kappaRE X (s : ℝ) ((3 + 4 / ε) * fMax X / fMin X)) ^ 2) *
                  ((sparsity β : ℝ) * Real.log (M : ℝ) / (n : ℝ)) } }

-- Corollary 6.2
def claim_5 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
      (n M s : ℕ) (σ A γ : ℝ) (X : Matrix (Fin n) (Fin M) ℝ) (f : Fin n → ℝ)
      (W : Fin n → Ω → ℝ) (βL : Ω → Fin M → ℝ),
      1 ≤ n → 2 ≤ M → 1 ≤ s → s ≤ M → 0 < σ → 2 * Real.sqrt 2 < A → 0 < γ →
      (∀ j : Fin M, 0 < colNorm X j) →
      IsIIDGaussian μ σ W →
      (∀ ω, IsLassoSol X (f + fun i => W i ω) (lassoR n M A σ) (βL ω)) →
      1 - (M : ℝ) ^ (1 - A ^ 2 / 8) ≤
        μ.real { ω |
          empNormSq (X.mulVec (βL ω) - f) ≤
            (1 + ε) * sInf { t : ℝ | ∃ β ∈ LambdaSet X s γ ((3 + 4 / ε) * fMax X / fMin X),
              t = empNormSq (X.mulVec β - f) +
                (C * (fMax X) ^ 2 * A ^ 2 * σ ^ 2 / γ ^ 2) *
                  ((sparsity β : ℝ) * Real.log (M : ℝ) / (n : ℝ)) } }

-- Proposition 6.3
def claim_6 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
      (n M s : ℕ) (σ A C₀ : ℝ) (X : Matrix (Fin n) (Fin M) ℝ) (f : Fin n → ℝ)
      (W : Fin n → Ω → ℝ) (βD : Ω → Fin M → ℝ),
      1 ≤ n → 2 ≤ M → 1 ≤ s → s ≤ M → 0 < σ → 2 * Real.sqrt 2 < A → 0 ≤ C₀ →
      (∀ j : Fin M, 0 < colNorm X j) →
      IsIIDGaussian μ σ W →
      let c₀ := (3 + 4 / ε) * fMax X / fMin X
      let κ := kappaRE X (s : ℝ) c₀
      let C₁ := 4 * ((1 + ε) * C₀ + C) * (phiMax X * (fMax X) ^ 2 / (κ ^ 2 * (fMin X) ^ 2))
      let s' := (s : ℝ) * max C₁ 1
      let κ₀ := kappaRE X s' c₀
      let C₂ := 16 * C₁ + C
      (∃ βbar : Fin M → ℝ, sparsity βbar ≤ s ∧
        empNormSq (X.mulVec βbar - f) ≤
          C₀ * (fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ ^ 2 * (sparsity βbar : ℝ)) →
      1 ≤ s' → s' ≤ (M : ℝ) →
      AssumpRE X s' c₀ →
      (∀ ω, IsDantzigSol X (f + fun i => W i ω) (lassoR n M A σ) (βD ω)) →
      1 - (M : ℝ) ^ (1 - A ^ 2 / 8) ≤
        μ.real { ω |
          empNormSq (X.mulVec (βD ω) - f) ≤
            (1 + ε) * sInf { t : ℝ | ∃ β : Fin M → ℝ, sparsity β = s ∧ t = empNormSq (X.mulVec β - f) } +
            C₂ * ((fMax X) ^ 2 * A ^ 2 * σ ^ 2 / κ₀ ^ 2) * ((s : ℝ) * Real.log (M : ℝ) / (n : ℝ)) }

-- Theorem 7.1
def claim_7 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (n M s : ℕ) (σ A : ℝ) (X : Matrix (Fin n) (Fin M) ℝ) (βstar : Fin M → ℝ)
    (W : Fin n → Ω → ℝ) (βD : Ω → Fin M → ℝ),
    1 ≤ n → 2 ≤ M → 1 ≤ s → s ≤ M → 0 < σ → Real.sqrt 2 < A →
    (∀ j : Fin M, colNorm X j = 1) →
    sparsity βstar ≤ s →
    IsIIDGaussian μ σ W →
    AssumpRE X (s : ℝ) 1 →
    (∀ ω, IsDantzigSol X (X.mulVec βstar + fun i => W i ω) (lassoR n M A σ) (βD ω)) →
    1 - (M : ℝ) ^ (1 - A ^ 2 / 2) ≤
      μ.real { ω |
        l1Norm (βD ω - βstar) ≤
          (8 * A / (kappaRE X (s : ℝ) 1) ^ 2) * σ * (s : ℝ) * Real.sqrt (Real.log (M : ℝ) / (n : ℝ)) ∧
        l2NormSq (X.mulVec (βD ω - βstar)) ≤
          (16 * A ^ 2 / (kappaRE X (s : ℝ) 1) ^ 2) * σ ^ 2 * (s : ℝ) * Real.log (M : ℝ) ∧
        (∀ m : ℕ, s ≤ m → s + m ≤ M → AssumpREm X s m 1 →
          ∀ p : ℝ, 1 < p → p ≤ 2 →
            lpNormPow p (βD ω - βstar) ≤
              (2 : ℝ) ^ (p - 1) * 8 * (1 + Real.sqrt ((s : ℝ) / (m : ℝ))) ^ (2 * (p - 1)) * (s : ℝ) *
                ((A * σ / (kappaREm X s m 1) ^ 2) * Real.sqrt (Real.log (M : ℝ) / (n : ℝ))) ^ p) }

-- Theorem 7.2
def claim_8 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (n M s : ℕ) (σ A : ℝ) (X : Matrix (Fin n) (Fin M) ℝ) (βstar : Fin M → ℝ)
    (W : Fin n → Ω → ℝ) (βL : Ω → Fin M → ℝ),
    1 ≤ n → 2 ≤ M → 1 ≤ s → s ≤ M → 0 < σ → 2 * Real.sqrt 2 < A →
    (∀ j : Fin M, colNorm X j = 1) →
    sparsity βstar ≤ s →
    IsIIDGaussian μ σ W →
    AssumpRE X (s : ℝ) 3 →
    (∀ ω, IsLassoSol X (X.mulVec βstar + fun i => W i ω) (lassoR n M A σ) (βL ω)) →
    1 - (M : ℝ) ^ (1 - A ^ 2 / 8) ≤
      μ.real { ω |
        l1Norm (βL ω - βstar) ≤
          (16 * A / (kappaRE X (s : ℝ) 3) ^ 2) * σ * (s : ℝ) * Real.sqrt (Real.log (M : ℝ) / (n : ℝ)) ∧
        l2NormSq (X.mulVec (βL ω - βstar)) ≤
          (16 * A ^ 2 / (kappaRE X (s : ℝ) 3) ^ 2) * σ ^ 2 * (s : ℝ) * Real.log (M : ℝ) ∧
        (sparsity (βL ω) : ℝ) ≤ (64 * phiMax X / (kappaRE X (s : ℝ) 3) ^ 2) * (s : ℝ) ∧
        (∀ m : ℕ, s ≤ m → s + m ≤ M → AssumpREm X s m 3 →
          ∀ p : ℝ, 1 < p → p ≤ 2 →
            lpNormPow p (βL ω - βstar) ≤
              16 * (1 + 3 * Real.sqrt ((s : ℝ) / (m : ℝ))) ^ (2 * (p - 1)) * (s : ℝ) *
                ((A * σ / (kappaREm X s m 3) ^ 2) * Real.sqrt (Real.log (M : ℝ) / (n : ℝ))) ^ p) }

-- Theorem 7.3
def claim_9 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (n M s : ℕ) (σ A : ℝ) (X : Matrix (Fin n) (Fin M) ℝ) (βstar : Fin M → ℝ)
    (W : Fin n → Ω → ℝ) (βD : Ω → Fin M → ℝ),
    1 ≤ n → 2 ≤ M → 1 ≤ s → s ≤ M → 0 < σ → Real.sqrt 2 < A →
    (∀ j : Fin M, colNorm X j = 1) →
    sparsity βstar ≤ s →
    IsIIDGaussian μ σ W →
    AssumpRE X (s : ℝ) 1 →
    (∀ ω, IsDantzigSol X (X.mulVec βstar + fun i => W i ω) (lassoR n M A σ) (βD ω)) →
    1 - (M : ℝ) ^ (1 - A ^ 2 / 2) ≤
      μ.real { ω |
        let y := X.mulVec βstar + fun i => W i ω
        let r := lassoR n M A σ
        sSup { t : ℝ | ∃ β : Fin M → ℝ, InDantzigSet X y r β ∧ sparsity β ≤ s ∧ t = l1Norm (βD ω - β) } ≤
          (8 * A / (kappaRE X (s : ℝ) 1) ^ 2) * σ * (s : ℝ) * Real.sqrt (Real.log (M : ℝ) / (n : ℝ)) ∧
        sSup { t : ℝ | ∃ β : Fin M → ℝ, InDantzigSet X y r β ∧ sparsity β ≤ s ∧ t = l2NormSq (X.mulVec (βD ω - β)) } ≤
          (16 * A ^ 2 / (kappaRE X (s : ℝ) 1) ^ 2) * σ ^ 2 * (s : ℝ) * Real.log (M : ℝ) ∧
        (∀ m : ℕ, s ≤ m → s + m ≤ M → AssumpREm X s m 1 →
          ∀ p : ℝ, 1 < p → p ≤ 2 →
            sSup { t : ℝ | ∃ β : Fin M → ℝ, InDantzigSet X y r β ∧ sparsity β ≤ s ∧ t = lpNormPow p (βD ω - β) } ≤
              (2 : ℝ) ^ (p - 1) * 8 * (1 + Real.sqrt ((s : ℝ) / (m : ℝ))) ^ (2 * (p - 1)) * (s : ℝ) *
                ((A * σ / (kappaREm X s m 1) ^ 2) * Real.sqrt (Real.log (M : ℝ) / (n : ℝ))) ^ p) }

-- Lemma B.1
def claim_10 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (n M : ℕ) (σ A : ℝ) (X : Matrix (Fin n) (Fin M) ℝ) (f : Fin n → ℝ)
    (W : Fin n → Ω → ℝ) (βL : Ω → Fin M → ℝ),
    1 ≤ n → 2 ≤ M → 0 < σ → 2 * Real.sqrt 2 < A →
    (∀ j : Fin M, 0 < colNorm X j) →
    IsIIDGaussian μ σ W →
    (∀ ω, IsLassoSol X (f + fun i => W i ω) (lassoR n M A σ) (βL ω)) →
    let r := lassoR n M A σ
    1 - (M : ℝ) ^ (1 - A ^ 2 / 8) ≤
      μ.real { ω |
        (∀ β : Fin M → ℝ,
          empNormSq (X.mulVec (βL ω) - f) + r * ∑ j : Fin M, colNorm X j * |βL ω j - β j| ≤
            empNormSq (X.mulVec β - f) + 4 * r * ∑ j ∈ support β, colNorm X j * |βL ω j - β j| ∧
          empNormSq (X.mulVec β - f) + 4 * r * ∑ j ∈ support β, colNorm X j * |βL ω j - β j| ≤
            empNormSq (X.mulVec β - f) +
              4 * r * Real.sqrt (sparsity β : ℝ) *
                Real.sqrt (∑ j ∈ support β, (colNorm X j) ^ 2 * |βL ω j - β j| ^ 2)) ∧
        linfNorm (fun j => dotProduct (fun i => X i j) (f - X.mulVec (βL ω)) / (n : ℝ)) ≤
          3 * r * fMax X / 2 ∧
        (sparsity (βL ω) : ℝ) ≤
          4 * phiMax X / (fMin X) ^ 2 * (empNormSq (X.mulVec (βL ω) - f) / r ^ 2) }

-- Corollary B.2
def claim_11 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (n M : ℕ) (σ A : ℝ) (X : Matrix (Fin n) (Fin M) ℝ) (β : Fin M → ℝ)
    (W : Fin n → Ω → ℝ) (βL : Ω → Fin M → ℝ),
    1 ≤ n → 2 ≤ M → 0 < σ → 2 * Real.sqrt 2 < A →
    (∀ j : Fin M, colNorm X j = 1) →
    IsIIDGaussian μ σ W →
    (∀ ω, IsLassoSol X (X.mulVec β + fun i => W i ω) (lassoR n M A σ) (βL ω)) →
    1 - (M : ℝ) ^ (1 - A ^ 2 / 8) ≤
      μ.real { ω |
        l1Norm (restrictVec (support β)ᶜ (βL ω - β)) ≤
          3 * l1Norm (restrictVec (support β) (βL ω - β)) }

-- Lemma B.3
def claim_12 : Prop :=
  (∀ (n M : ℕ) (r : ℝ) (X : Matrix (Fin n) (Fin M) ℝ) (y : Fin n → ℝ) (β βD : Fin M → ℝ),
    InDantzigSet X y r β → IsDantzigSol X y r βD →
    l1Norm (restrictVec (support β)ᶜ (βD - β)) ≤ l1Norm (restrictVec (support β) (βD - β))) ∧
  (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (n M : ℕ) (σ A : ℝ) (X : Matrix (Fin n) (Fin M) ℝ) (f : Fin n → ℝ)
    (W : Fin n → Ω → ℝ) (βD : Ω → Fin M → ℝ),
    1 ≤ n → 2 ≤ M → 0 < σ → Real.sqrt 2 < A →
    (∀ j : Fin M, 0 < colNorm X j) →
    IsIIDGaussian μ σ W →
    (∀ ω, IsDantzigSol X (f + fun i => W i ω) (lassoR n M A σ) (βD ω)) →
    1 - (M : ℝ) ^ (1 - A ^ 2 / 2) ≤
      μ.real { ω |
        linfNorm (fun j => dotProduct (fun i => X i j) (f - X.mulVec (βD ω)) / (n : ℝ)) ≤
          2 * lassoR n M A σ * fMax X })

-- ============================================================================
-- Part 3: Finite-dimensional linear algebra, norms, KKT, existence, top-m blocks
-- ============================================================================

private lemma l1Norm_nonneg {M : ℕ} (x : Fin M → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma l2NormSq_nonneg {M : ℕ} (x : Fin M → ℝ) : 0 ≤ l2NormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma l2Norm_nonneg {M : ℕ} (x : Fin M → ℝ) : 0 ≤ l2Norm x :=
  Real.sqrt_nonneg _

private lemma l2Norm_sq {M : ℕ} (x : Fin M → ℝ) : (l2Norm x) ^ 2 = l2NormSq x :=
  Real.sq_sqrt (l2NormSq_nonneg x)

private lemma l2NormSq_pos_of_ne_zero {M : ℕ} {x : Fin M → ℝ} (hx : x ≠ 0) : 0 < l2NormSq x := by
  have hex : ∃ j : Fin M, x j ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  rcases hex with ⟨j₀, hj₀⟩
  have hterm : 0 < (x j₀) ^ 2 := sq_pos_of_ne_zero hj₀
  have hle : (x j₀) ^ 2 ≤ ∑ j : Fin M, (x j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ j₀)
  exact lt_of_lt_of_le hterm hle

private lemma l2Norm_pos_of_ne_zero {M : ℕ} {x : Fin M → ℝ} (hx : x ≠ 0) : 0 < l2Norm x :=
  Real.sqrt_pos.mpr (l2NormSq_pos_of_ne_zero hx)

private lemma l1Norm_pos_of_ne_zero {M : ℕ} {x : Fin M → ℝ} (hx : x ≠ 0) : 0 < l1Norm x := by
  have hex : ∃ j : Fin M, x j ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  rcases hex with ⟨j₀, hj₀⟩
  have hterm : 0 < |x j₀| := abs_pos.mpr hj₀
  have hle : |x j₀| ≤ ∑ j : Fin M, |x j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ j₀)
  exact lt_of_lt_of_le hterm hle

private lemma empNormSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ empNormSq v :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n)

private lemma empNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ empNorm v :=
  Real.sqrt_nonneg _

private lemma empNorm_sq {n : ℕ} (v : Fin n → ℝ) : (empNorm v) ^ 2 = empNormSq v :=
  Real.sq_sqrt (empNormSq_nonneg v)

private lemma empNormSq_eq_l2NormSq_div {n : ℕ} (v : Fin n → ℝ) :
    empNormSq v = l2NormSq v / (n : ℝ) := rfl

private lemma empNorm_eq_l2Norm_div_sqrt {n : ℕ} (v : Fin n → ℝ) :
    empNorm v = l2Norm v / Real.sqrt (n : ℝ) := by
  unfold empNorm empNormSq l2Norm l2NormSq
  rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private lemma empNormSq_neg {n : ℕ} (v : Fin n → ℝ) : empNormSq (-v) = empNormSq v := by
  unfold empNormSq; congr 1; refine Finset.sum_congr rfl fun i _ => by simp

private lemma empNormSq_sub_comm {n : ℕ} (u v : Fin n → ℝ) :
    empNormSq (u - v) = empNormSq (v - u) := by
  rw [← neg_sub u v, empNormSq_neg]

private lemma empNorm_add_le {n : ℕ} (u v : Fin n → ℝ) :
    empNorm (u + v) ≤ empNorm u + empNorm v := by
  by_cases hn : n = 0
  · subst hn; simp [empNorm, empNormSq]
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hcs : (∑ i : Fin n, u i * v i) ^ 2 ≤ (∑ i : Fin n, (u i) ^ 2) * (∑ i : Fin n, (v i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    have hdot : ∑ i : Fin n, u i * v i ≤ l2Norm u * l2Norm v := by
      unfold l2Norm; rw [← Real.sqrt_mul (l2NormSq_nonneg u)]
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt hcs)
    have hsq : l2NormSq (u + v) ≤ (l2Norm u + l2Norm v) ^ 2 := by
      unfold l2NormSq
      have hexp : ∑ i : Fin n, (u i + v i) ^ 2 =
          (∑ i : Fin n, (u i) ^ 2) + 2 * (∑ i : Fin n, u i * v i) + (∑ i : Fin n, (v i) ^ 2) := by
        simp only [add_sq, Finset.sum_add_distrib]
        congr 1; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [show (∑ i : Fin n, ((u + v) i) ^ 2) = ∑ i : Fin n, (u i + v i) ^ 2 from rfl, hexp]
      have h1 : l2Norm u ^ 2 = ∑ i, (u i) ^ 2 := l2Norm_sq u
      have h2 : l2Norm v ^ 2 = ∑ i, (v i) ^ 2 := l2Norm_sq v
      nlinarith
    have hl2 : l2Norm (u + v) ≤ l2Norm u + l2Norm v :=
      Real.sqrt_le_iff.mpr ⟨by linarith [l2Norm_nonneg u, l2Norm_nonneg v], hsq⟩
    rw [empNorm_eq_l2Norm_div_sqrt, empNorm_eq_l2Norm_div_sqrt, empNorm_eq_l2Norm_div_sqrt, ← add_div]
    exact div_le_div_of_nonneg_right hl2 (Real.sqrt_nonneg _)

private lemma empNorm_sub_le {n : ℕ} (u v w : Fin n → ℝ) :
    empNorm (u - w) ≤ empNorm (u - v) + empNorm (v - w) := by
  have : u - w = (u - v) + (v - w) := by ext i; simp
  rw [this]; exact empNorm_add_le _ _

private lemma empNormSq_sub_expand {n : ℕ} (u v : Fin n → ℝ) :
    empNormSq (u - v) = empNormSq u - 2 * dotProduct u v / (n : ℝ) + empNormSq v := by
  unfold empNormSq dotProduct
  have h : ∑ i : Fin n, (u i - v i) ^ 2 =
      (∑ i, (u i) ^ 2) - 2 * (∑ i, u i * v i) + (∑ i, (v i) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 1; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [show (∑ i : Fin n, ((u - v) i) ^ 2) = ∑ i, (u i - v i) ^ 2 from rfl, h]; ring

private lemma linfNorm_nonneg {M : ℕ} (x : Fin M → ℝ) : 0 ≤ linfNorm x := by
  unfold linfNorm
  have hfin : (insert (0 : ℝ) (Set.range fun j : Fin M => |x j|)).Finite :=
    (Set.finite_range _).insert 0
  exact le_csSup hfin.bddAbove (Set.mem_insert 0 _)

private lemma abs_le_linfNorm {M : ℕ} (x : Fin M → ℝ) (j : Fin M) : |x j| ≤ linfNorm x := by
  unfold linfNorm
  have hfin : (insert (0 : ℝ) (Set.range fun j : Fin M => |x j|)).Finite :=
    (Set.finite_range _).insert 0
  exact le_csSup hfin.bddAbove (Set.mem_insert_of_mem 0 (Set.mem_range_self j))

private lemma linfNorm_le_iff {M : ℕ} {x : Fin M → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    linfNorm x ≤ c ↔ ∀ j : Fin M, |x j| ≤ c := by
  unfold linfNorm
  have hne : (insert (0 : ℝ) (Set.range fun j : Fin M => |x j|)).Nonempty :=
    ⟨0, Set.mem_insert 0 _⟩
  rw [csSup_le_iff ((Set.finite_range _).insert 0).bddAbove hne]
  constructor
  · intro h j; exact h _ (Set.mem_insert_of_mem 0 (Set.mem_range_self j))
  · intro h t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ⟨j, rfl⟩
    · exact hc
    · exact h j

private lemma colNorm_le_fMax {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (j : Fin M) :
    colNorm X j ≤ fMax X := by
  unfold fMax
  exact le_csSup ((Set.finite_range _).insert 0).bddAbove (Set.mem_insert_of_mem 0 (Set.mem_range_self j))

private lemma fMin_le_colNorm {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (j : Fin M) :
    fMin X ≤ colNorm X j := by
  unfold fMin
  exact csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self j)

private lemma fMin_pos_of_colNorm_pos {n M : ℕ} (hM : 1 ≤ M) (X : Matrix (Fin n) (Fin M) ℝ)
    (hcol : ∀ j : Fin M, 0 < colNorm X j) : 0 < fMin X := by
  classical
  haveI : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := Finset.univ_nonempty
  rcases Finset.exists_min_image Finset.univ (colNorm X) hne with ⟨j₀, _, hj₀⟩
  have hle : colNorm X j₀ ≤ fMin X := by
    unfold fMin
    refine le_csInf ⟨colNorm X j₀, Set.mem_range_self j₀⟩ ?_
    rintro _ ⟨j, rfl⟩; exact hj₀ j (Finset.mem_univ j)
  linarith [hcol j₀]

private lemma fMin_le_fMax {n M : ℕ} (hM : 1 ≤ M) (X : Matrix (Fin n) (Fin M) ℝ) :
    fMin X ≤ fMax X :=
  (fMin_le_colNorm X ⟨0, by omega⟩).trans (colNorm_le_fMax X ⟨0, by omega⟩)

private lemma fMax_eq_one_of_unit {n M : ℕ} (hM : 1 ≤ M) (X : Matrix (Fin n) (Fin M) ℝ)
    (hcol : ∀ j : Fin M, colNorm X j = 1) : fMax X = 1 := by
  apply le_antisymm
  · unfold fMax
    refine csSup_le ⟨0, Set.mem_insert 0 _⟩ ?_
    rintro _ (rfl | ⟨j, rfl⟩)
    · norm_num
    · rw [hcol j]
  · rw [← hcol ⟨0, by omega⟩]; exact colNorm_le_fMax X ⟨0, by omega⟩

private lemma fMin_eq_one_of_unit {n M : ℕ} (hM : 1 ≤ M) (X : Matrix (Fin n) (Fin M) ℝ)
    (hcol : ∀ j : Fin M, colNorm X j = 1) : fMin X = 1 := by
  apply le_antisymm
  · rw [← hcol ⟨0, by omega⟩]; exact fMin_le_colNorm X ⟨0, by omega⟩
  · unfold fMin
    refine le_csInf ⟨colNorm X ⟨0, by omega⟩, Set.mem_range_self _⟩ ?_
    rintro _ ⟨j, rfl⟩; rw [hcol j]

private lemma l1Norm_restrict_add_compl {M : ℕ} (J : Finset (Fin M)) (x : Fin M → ℝ) :
    l1Norm (restrictVec J x) + l1Norm (restrictVec Jᶜ x) = l1Norm x := by
  classical
  unfold l1Norm restrictVec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ J
  · simp [hj]
  · simp [hj]

private lemma l1Norm_restrict_eq_sum {M : ℕ} (J : Finset (Fin M)) (x : Fin M → ℝ) :
    l1Norm (restrictVec J x) = ∑ j ∈ J, |x j| := by
  classical
  unfold l1Norm restrictVec
  have h1 : ∑ j ∈ Finset.univ, |if j ∈ J then x j else 0| =
      ∑ j ∈ Finset.univ, if j ∈ J then |x j| else 0 :=
    Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [h1, ← Finset.sum_filter]
  congr 1; ext j; simp

private lemma l2NormSq_restrict_eq_sum {M : ℕ} (J : Finset (Fin M)) (x : Fin M → ℝ) :
    l2NormSq (restrictVec J x) = ∑ j ∈ J, (x j) ^ 2 := by
  classical
  unfold l2NormSq restrictVec
  have h1 : ∑ j ∈ Finset.univ, (if j ∈ J then x j else 0) ^ 2 =
      ∑ j ∈ Finset.univ, if j ∈ J then (x j) ^ 2 else 0 :=
    Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [h1, ← Finset.sum_filter]
  congr 1; ext j; simp

private lemma l1Norm_restrict_le_sqrt_card_mul_l2 {M : ℕ} (J : Finset (Fin M)) (x : Fin M → ℝ) :
    l1Norm (restrictVec J x) ≤ Real.sqrt (J.card : ℝ) * l2Norm (restrictVec J x) := by
  rw [l1Norm_restrict_eq_sum, l2Norm, l2NormSq_restrict_eq_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) (fun j => |x j|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  rw [← Real.sqrt_mul (Nat.cast_nonneg J.card)]
  exact Real.le_sqrt_of_sq_le hcs

private lemma l2Norm_restrict_mono {M : ℕ} {J₁ J₂ : Finset (Fin M)} (hsub : J₁ ⊆ J₂) (x : Fin M → ℝ) :
    l2Norm (restrictVec J₁ x) ≤ l2Norm (restrictVec J₂ x) := by
  unfold l2Norm
  refine Real.sqrt_le_sqrt ?_
  rw [l2NormSq_restrict_eq_sum, l2NormSq_restrict_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

private lemma l2NormSq_restrict_union {M : ℕ} {J₁ J₂ : Finset (Fin M)} (hd : Disjoint J₁ J₂)
    (x : Fin M → ℝ) :
    l2NormSq (restrictVec (J₁ ∪ J₂) x) = l2NormSq (restrictVec J₁ x) + l2NormSq (restrictVec J₂ x) := by
  rw [l2NormSq_restrict_eq_sum, l2NormSq_restrict_eq_sum, l2NormSq_restrict_eq_sum,
    Finset.sum_union hd]

private lemma l2Norm_add_compl_le {M : ℕ} (J : Finset (Fin M)) (x : Fin M → ℝ) :
    l2Norm x ≤ l2Norm (restrictVec J x) + l2Norm (restrictVec Jᶜ x) := by
  have hsq : l2NormSq x = l2NormSq (restrictVec J x) + l2NormSq (restrictVec Jᶜ x) := by
    rw [← l2NormSq_restrict_union disjoint_compl_right, Finset.union_compl, l2NormSq_restrict_eq_sum]
    rfl
  have h1 := l2Norm_nonneg (restrictVec J x)
  have h2 := l2Norm_nonneg (restrictVec Jᶜ x)
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  rw [hsq, ← l2Norm_sq (restrictVec J x), ← l2Norm_sq (restrictVec Jᶜ x)]
  nlinarith

private lemma abs_dotProduct_le_linf_mul_l1 {M : ℕ} (a b : Fin M → ℝ) :
    |dotProduct a b| ≤ linfNorm a * l1Norm b := by
  unfold dotProduct l1Norm
  calc |∑ j : Fin M, a j * b j| ≤ ∑ j : Fin M, |a j * b j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin M, |a j| * |b j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j : Fin M, linfNorm a * |b j| :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (abs_le_linfNorm a j) (abs_nonneg _)
    _ = linfNorm a * ∑ j : Fin M, |b j| := (Finset.mul_sum _ _ _).symm

private lemma dotProduct_mulVec_comm {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ)
    (δ : Fin M → ℝ) (v : Fin n → ℝ) :
    dotProduct (X.mulVec δ) v = ∑ j : Fin M, δ j * dotProduct (fun i => X i j) v := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

-- Hölder interpolation: ∑ a_j ≤ b₁, ∑ a_j² ≤ b₂ ⇒ ∑ a_j^p ≤ b₁^(2-p) * b₂^(p-1) for 1 < p ≤ 2
private lemma holder_lp_interp {M : ℕ} (a : Fin M → ℝ) (ha : ∀ j, 0 ≤ a j)
    {b₁ b₂ p : ℝ} (hb₁ : ∑ j, a j ≤ b₁) (hb₂ : ∑ j, (a j) ^ 2 ≤ b₂)
    (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∑ j : Fin M, (a j) ^ p ≤ b₁ ^ (2 - p) * b₂ ^ (p - 1) := by
  have hb₁0 : 0 ≤ b₁ := le_trans (Finset.sum_nonneg fun j _ => ha j) hb₁
  have hb₂0 : 0 ≤ b₂ := le_trans (Finset.sum_nonneg fun j _ => sq_nonneg (a j)) hb₂
  by_cases hp_eq : p = 2
  · subst hp_eq; simp only [sub_self, Real.rpow_zero, one_mul, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one, Real.rpow_two]; exact hb₂
  · have hp_lt : p < 2 := lt_of_le_of_ne hp2 hp_eq
    let q₁ : ℝ := 1 / (2 - p)
    let q₂ : ℝ := 1 / (p - 1)
    have hq₁_gt : 1 < q₁ := by dsimp only [q₁]; rw [one_lt_div (by linarith)]; linarith
    have hq₂_gt : 1 < q₂ := by dsimp only [q₂]; rw [one_lt_div (by linarith)]; linarith
    have hconj : Real.HolderConjugate q₁ q₂ := by
      refine Real.holderConjugate_iff.mpr ⟨hq₁_gt, ?_⟩
      dsimp only [q₁, q₂]; field_simp; ring
    have hrew : ∀ j : Fin M, (a j) ^ p = (a j) ^ (2 - p) * (a j) ^ (2 * (p - 1)) := fun j => by
      rw [← Real.rpow_add' (ha j) (by linarith)]; congr 1; ring
    rw [Finset.sum_congr rfl fun j _ => hrew j]
    have hh := Real.inner_le_Lp_mul_Lq Finset.univ
      (fun j => (a j) ^ (2 - p)) (fun j => (a j) ^ (2 * (p - 1))) hconj
    have hL : ∑ j : Fin M, (a j) ^ (2 - p) * (a j) ^ (2 * (p - 1)) ≤
        (∑ j : Fin M, ((a j) ^ (2 - p)) ^ q₁) ^ (1 / q₁) *
        (∑ j : Fin M, ((a j) ^ (2 * (p - 1))) ^ q₂) ^ (1 / q₂) := by
      simpa only [abs_of_nonneg (Real.rpow_nonneg (ha _) _)] using hh
    have h1 : ∀ j : Fin M, ((a j) ^ (2 - p)) ^ q₁ = a j := fun j => by
      rw [← Real.rpow_mul (ha j)]; dsimp only [q₁]
      rw [mul_one_div_cancel (by linarith : (2 : ℝ) - p ≠ 0), Real.rpow_one]
    have h2 : ∀ j : Fin M, ((a j) ^ (2 * (p - 1))) ^ q₂ = (a j) ^ 2 := fun j => by
      rw [← Real.rpow_mul (ha j)]; dsimp only [q₂]
      rw [show 2 * (p - 1) * (1 / (p - 1)) = (2 : ℝ) by field_simp, Real.rpow_two]
    have h1q₁ : 1 / q₁ = 2 - p := by dsimp only [q₁]; field_simp
    have h1q₂ : 1 / q₂ = p - 1 := by dsimp only [q₂]; field_simp
    simp only [h1, h2, h1q₁, h1q₂] at hL
    exact hL.trans (mul_le_mul
      (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => ha j) hb₁ (by linarith))
      (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => sq_nonneg _) hb₂ (by linarith))
      (Real.rpow_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) _)
      (Real.rpow_nonneg hb₁0 _))

-- Rayleigh quotient & phiMax bounds
private lemma quadForm_le_bdd {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) :
    ∃ B : ℝ, ∀ x : Fin M → ℝ, x ≠ 0 → quadForm X x / l2NormSq x ≤ B := by
  let B := ∑ i : Fin n, ∑ j : Fin M, (X i j) ^ 2
  refine ⟨B / (n : ℝ), fun x hx => ?_⟩
  have hx2 : 0 < l2NormSq x := l2NormSq_pos_of_ne_zero hx
  rw [div_le_iff₀ hx2]
  unfold quadForm empNormSq
  have hcs : ∀ i : Fin n, (X.mulVec x i) ^ 2 ≤ (∑ j : Fin M, (X i j) ^ 2) * l2NormSq x := fun i => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => X i j) x
    simpa [Matrix.mulVec, dotProduct, l2NormSq] using h
  have hsum : ∑ i : Fin n, (X.mulVec x i) ^ 2 ≤ B * l2NormSq x := by
    calc _ ≤ ∑ i : Fin n, (∑ j : Fin M, (X i j) ^ 2) * l2NormSq x := Finset.sum_le_sum fun i _ => hcs i
      _ = B * l2NormSq x := (Finset.sum_mul _ _ _).symm
  by_cases hn : n = 0
  · subst hn; simp
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsum (le_of_lt hn0)

private lemma quadForm_le_phiMax_mul_l2NormSq {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (x : Fin M → ℝ) :
    quadForm X x ≤ phiMax X * l2NormSq x := by
  by_cases hx : x = 0
  · subst hx; simp [quadForm, empNormSq, l2NormSq]
  · have hx2 : 0 < l2NormSq x := l2NormSq_pos_of_ne_zero hx
    rcases quadForm_le_bdd X with ⟨B, hB⟩
    have hbdd : BddAbove (insert (0 : ℝ) { t : ℝ | ∃ x : Fin M → ℝ, x ≠ 0 ∧ t = quadForm X x / l2NormSq x }) := by
      refine ⟨max 0 B, ?_⟩
      rintro t (rfl | ⟨y, hy, rfl⟩)
      · exact le_max_left 0 B
      · exact (hB y hy).trans (le_max_right 0 B)
    have hle : quadForm X x / l2NormSq x ≤ phiMax X :=
      le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩)
    exact (div_le_iff₀ hx2).mp hle

private lemma phiMax_nonneg {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) : 0 ≤ phiMax X := by
  rcases quadForm_le_bdd X with ⟨B, hB⟩
  have hbdd : BddAbove (insert (0 : ℝ) { t : ℝ | ∃ x : Fin M → ℝ, x ≠ 0 ∧ t = quadForm X x / l2NormSq x }) := by
    refine ⟨max 0 B, ?_⟩
    rintro t (rfl | ⟨y, hy, rfl⟩)
    · exact le_max_left 0 B
    · exact (hB y hy).trans (le_max_right 0 B)
  exact le_csSup hbdd (Set.mem_insert 0 _)

-- Key dual Rayleigh bound: (1/n²) ∑_j (x_j^T v)² ≤ phiMax * empNormSq v (no SVD needed!)
private lemma sum_col_dot_sq_le_phiMax {n M : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin M) ℝ)
    (v : Fin n → ℝ) :
    (∑ j : Fin M, (dotProduct (fun i => X i j) v) ^ 2) / ((n : ℝ) ^ 2) ≤ phiMax X * empNormSq v := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let u : Fin M → ℝ := fun j => dotProduct (fun i => X i j) v
  have hlhs : ∑ j : Fin M, (dotProduct (fun i => X i j) v) ^ 2 = l2NormSq u := rfl
  rw [hlhs]
  by_cases hu : u = 0
  · rw [hu]; simp [l2NormSq]; exact mul_nonneg (phiMax_nonneg X) (empNormSq_nonneg v)
  · have hu2 : 0 < l2NormSq u := l2NormSq_pos_of_ne_zero hu
    have hdot : l2NormSq u = dotProduct (X.mulVec u) v := by
      rw [dotProduct_mulVec_comm]; unfold l2NormSq; refine Finset.sum_congr rfl fun j _ => by ring
    have hcs : (l2NormSq u) ^ 2 ≤ l2NormSq (X.mulVec u) * l2NormSq v := by
      rw [hdot]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (X.mulVec u) v
    have hq : l2NormSq (X.mulVec u) / (n : ℝ) ≤ phiMax X * l2NormSq u :=
      quadForm_le_phiMax_mul_l2NormSq X u
    have hq' : l2NormSq (X.mulVec u) ≤ (n : ℝ) * phiMax X * l2NormSq u := by
      have := (div_le_iff₀ hn0).mp hq; linarith
    have hmul : (l2NormSq u) ^ 2 ≤ ((n : ℝ) * phiMax X * l2NormSq u) * l2NormSq v :=
      hcs.trans (mul_le_mul_of_nonneg_right hq' (l2NormSq_nonneg v))
    have hcancel : l2NormSq u ≤ (n : ℝ) * phiMax X * l2NormSq v := by
      nlinarith
    rw [empNormSq_eq_l2NormSq_div, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    have : phiMax X * (l2NormSq v / (n : ℝ)) * (n : ℝ) ^ 2 = (n : ℝ) * phiMax X * l2NormSq v := by
      field_simp
    linarith

-- Lasso KKT optimality conditions (derived directly from directional perturbations βL + t • e_j)
private lemma lasso_kkt {n M : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin M) ℝ) (y : Fin n → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (βL : Fin M → ℝ) (hL : IsLassoSol X y r βL) (j : Fin M) :
    (βL j ≠ 0 → dotProduct (fun i => X i j) (y - X.mulVec βL) / (n : ℝ) =
        r * colNorm X j * (if 0 < βL j then 1 else -1)) ∧
    |dotProduct (fun i => X i j) (y - X.mulVec βL) / (n : ℝ)| ≤ r * colNorm X j := by
  let g : ℝ := dotProduct (fun i => X i j) (y - X.mulVec βL) / (n : ℝ)
  let c : ℝ := colNorm X j
  have hc0 : 0 ≤ c := empNorm_nonneg _
  have hrc0 : 0 ≤ r * c := mul_nonneg hr hc0
  have hpert : ∀ t : ℝ, 0 ≤ -2 * t * g + t ^ 2 * c ^ 2 + 2 * r * c * (|βL j + t| - |βL j|) := by
    intro t
    let β' : Fin M → ℝ := Function.update βL j (βL j + t)
    have hle := hL β'
    have hdiff_mv : ∀ i : Fin n, (y - X.mulVec β') i = (y - X.mulVec βL) i - t * X i j := fun i => by
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, β']
      have hsum : ∑ k : Fin M, X i k * Function.update βL j (βL j + t) k =
          (∑ k : Fin M, X i k * βL k) + t * X i j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [Function.update_self]
        have hrest : ∑ k ∈ Finset.univ.erase j, X i k * Function.update βL j (βL j + t) k =
            ∑ k ∈ Finset.univ.erase j, X i k * βL k :=
          Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hrest]; ring
      rw [hsum]; ring
    have hS : empNormSq (y - X.mulVec β') - empNormSq (y - X.mulVec βL) =
        -2 * t * g + t ^ 2 * c ^ 2 := by
      have hc2 : c ^ 2 = (∑ i : Fin n, (X i j) ^ 2) / (n : ℝ) := empNorm_sq (fun i => X i j)
      unfold empNormSq
      rw [show (∑ i : Fin n, ((y - X.mulVec β') i) ^ 2) =
          ∑ i : Fin n, ((y - X.mulVec βL) i - t * X i j) ^ 2 from
        Finset.sum_congr rfl fun i _ => by rw [hdiff_mv i]]
      have hexp : ∑ i : Fin n, ((y - X.mulVec βL) i - t * X i j) ^ 2 =
          (∑ i : Fin n, ((y - X.mulVec βL) i) ^ 2) -
          2 * t * (∑ i : Fin n, X i j * (y - X.mulVec βL) i) +
          t ^ 2 * (∑ i : Fin n, (X i j) ^ 2) := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        congr 1
        · congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, hc2]; dsimp only [g, dotProduct]; ring
    have hP : (∑ k : Fin M, colNorm X k * |β' k|) - (∑ k : Fin M, colNorm X k * |βL k|) =
        c * (|βL j + t| - |βL j|) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [β', Function.update_self]
      have hrest : ∑ k ∈ Finset.univ.erase j, colNorm X k * |Function.update βL j (βL j + t) k| =
          ∑ k ∈ Finset.univ.erase j, colNorm X k * |βL k| :=
        Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hrest]; dsimp only [c]; ring
    unfold lassoObj at hle
    have hP' : 2 * r * (∑ k : Fin M, colNorm X k * |β' k|) - 2 * r * (∑ k : Fin M, colNorm X k * |βL k|) =
        2 * r * (c * (|βL j + t| - |βL j|)) := by rw [← mul_sub, hP]
    linarith
  have hlin_zero : ∀ a : ℝ, (∀ ε > 0, ∃ t : ℝ, 0 < t ∧ t < ε ∧ 0 ≤ a * t + t ^ 2 * c ^ 2) → 0 ≤ a := by
    intro a h; by_contra ha
    have ha' : a < 0 := lt_of_not_ge ha
    rcases h (-a / (c ^ 2 + 1)) (div_pos (by linarith) (by positivity)) with ⟨t, ht0, htlt, hge⟩
    have h1 : t * c ^ 2 < -a := by
      have hden : (0 : ℝ) < c ^ 2 + 1 := by positivity
      have hle : (-a / (c ^ 2 + 1)) * c ^ 2 ≤ -a := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith
      nlinarith
    nlinarith
  have habs : |g| ≤ r * c := by
    rw [abs_le]; constructor
    · have hge : 0 ≤ 2 * (g + r * c) := hlin_zero (2 * (g + r * c)) fun ε hε => by
        refine ⟨ε / 2, by linarith, by linarith, ?_⟩
        have h0 := hpert (-(ε / 2))
        have htri : |βL j + -(ε / 2)| - |βL j| ≤ ε / 2 := by
          have := abs_add_le (βL j) (-(ε / 2)); rw [abs_neg, abs_of_pos (by linarith : 0 < ε / 2)] at this; linarith
        nlinarith
      linarith
    · have hge : 0 ≤ 2 * (r * c - g) := hlin_zero (2 * (r * c - g)) fun ε hε => by
        refine ⟨ε / 2, by linarith, by linarith, ?_⟩
        have h0 := hpert (ε / 2)
        have htri : |βL j + ε / 2| - |βL j| ≤ ε / 2 := by
          have := abs_add_le (βL j) (ε / 2); rw [abs_of_pos (by linarith : 0 < ε / 2)] at this; linarith
        nlinarith
      linarith
  refine ⟨fun hnz => ?_, habs⟩
  by_cases hpos : 0 < βL j
  · rw [if_pos hpos, mul_one]
    have hge1 : 0 ≤ 2 * (r * c - g) := by linarith [(abs_le.mp habs).2]
    have hge2 : 0 ≤ 2 * (g - r * c) := hlin_zero (2 * (g - r * c)) fun ε hε => by
      let t := min (ε / 2) (βL j / 2)
      refine ⟨t, lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
      have h0 := hpert (-t)
      have ht_le : t ≤ βL j / 2 := min_le_right _ _
      have hab : |βL j + -t| - |βL j| = -t := by
        rw [abs_of_pos (by linarith : 0 < βL j + -t), abs_of_pos hpos]; ring
      rw [hab] at h0; nlinarith
    linarith
  · rw [if_neg hpos, mul_neg_one]
    have hneg : βL j < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hnz
    have hge1 : 0 ≤ 2 * (g + r * c) := by linarith [(abs_le.mp habs).1]
    have hge2 : 0 ≤ 2 * (-g - r * c) := hlin_zero (2 * (-g - r * c)) fun ε hε => by
      let t := min (ε / 2) (-βL j / 2)
      refine ⟨t, lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
      have h0 := hpert t
      have ht_le : t ≤ -βL j / 2 := min_le_right _ _
      have hab : |βL j + t| - |βL j| = -t := by
        rw [abs_of_neg (by linarith : βL j + t < 0), abs_of_neg hneg]; ring
      rw [hab] at h0; nlinarith
    linarith

private lemma lassoSol_inDantzigSet {n M : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin M) ℝ)
    (y : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) (hcol : ∀ j, 0 < colNorm X j)
    {βL : Fin M → ℝ} (hL : IsLassoSol X y r βL) :
    InDantzigSet X y r βL := fun j => by
  have hk := (lasso_kkt hn X y hr βL hL j).2
  have hc : 0 < colNorm X j := hcol j
  have hrew : dotProduct (fun i => X i j) (y - X.mulVec βL) / ((n : ℝ) * colNorm X j) =
      (dotProduct (fun i => X i j) (y - X.mulVec βL) / (n : ℝ)) / colNorm X j := by
    rw [div_div]
  rw [hrew, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  exact hk

-- Existence of a Lasso minimizer by compactness + coercivity
private lemma exists_lassoSol {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) (y : Fin n → ℝ)
    {r : ℝ} (hr : 0 < r) (hcol : ∀ j : Fin M, 0 < colNorm X j) :
    ∃ βL : Fin M → ℝ, IsLassoSol X y r βL := by
  by_cases hM : M = 0
  · subst hM; exact ⟨Fin.elim0, fun β => by have : β = Fin.elim0 := funext fun j => Fin.elim0 j; rw [this]⟩
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
    have hfm : 0 < fMin X := fMin_pos_of_colNorm_pos hM1 X hcol
    let B : ℝ := empNormSq y / (2 * r * fMin X)
    have hB0 : 0 ≤ B := div_nonneg (empNormSq_nonneg y) (by positivity)
    let K : Set (Fin M → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-B) B
    have hK_comp : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    have hK_ne : K.Nonempty := ⟨0, fun _ _ => ⟨by simp only [Pi.zero_apply]; linarith, by simp only [Pi.zero_apply]; exact hB0⟩⟩
    have hcont_sum : ∀ {k : ℕ} (s : Finset (Fin k)) (g : Fin k → (Fin M → ℝ) → ℝ),
        (∀ i ∈ s, Continuous (g i)) → Continuous (fun β => ∑ i ∈ s, g i β) := by
      intro k s g
      induction s using Finset.induction with
      | empty => intro _; simp only [Finset.sum_empty]; exact continuous_const
      | insert a t ha ih =>
        intro hg
        have heq : (fun β => ∑ i ∈ insert a t, g i β) = fun β => g a β + ∑ i ∈ t, g i β := by
          ext β; exact Finset.sum_insert ha
        rw [heq]
        exact (hg a (Finset.mem_insert_self a t)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hcont : Continuous (lassoObj X y r) := by
      unfold lassoObj empNormSq
      refine Continuous.add ?_ ?_
      · refine Continuous.div_const ?_ _
        refine hcont_sum (k := n) Finset.univ (fun i β => ((y - X.mulVec β) i) ^ 2) fun i _ => ?_
        have hsub : Continuous (fun β : Fin M → ℝ => (y - X.mulVec β) i) := by
          have heq : (fun β : Fin M → ℝ => (y - X.mulVec β) i) =
              fun β => y i - ∑ j : Fin M, X i j * β j := by
            ext β; simp [Matrix.mulVec, dotProduct]
          rw [heq]
          exact continuous_const.sub (hcont_sum (k := M) Finset.univ (fun j β => X i j * β j) fun j _ =>
            continuous_const.mul (continuous_apply j))
        exact hsub.pow 2
      · exact continuous_const.mul (hcont_sum (k := M) Finset.univ (fun j β => colNorm X j * |β j|) fun j _ =>
          continuous_const.mul (continuous_abs.comp (continuous_apply j)))
    rcases hK_comp.exists_isMinOn hK_ne hcont.continuousOn with ⟨βL, hβLK, hmin⟩
    refine ⟨βL, fun β => ?_⟩
    by_cases hβK : β ∈ K
    · exact hmin hβK
    · have h0K : (0 : Fin M → ℝ) ∈ K := fun _ _ => ⟨by simp only [Pi.zero_apply]; linarith, by simp only [Pi.zero_apply]; exact hB0⟩
      have hβL_le_0 : lassoObj X y r βL ≤ empNormSq y := by
        have h := hmin h0K
        simpa [lassoObj, Matrix.mulVec_zero] using h
      have hex : ∃ j : Fin M, B < |β j| := by
        by_contra hall; push Not at hall
        exact hβK fun j _ => abs_le.mp (hall j)
      rcases hex with ⟨j₀, hj₀⟩
      have hpen : empNormSq y < 2 * r * ∑ j : Fin M, colNorm X j * |β j| := by
        have h1 : colNorm X j₀ * |β j₀| ≤ ∑ j : Fin M, colNorm X j * |β j| :=
          Finset.single_le_sum (fun j _ => mul_nonneg (empNorm_nonneg _) (abs_nonneg _)) (Finset.mem_univ j₀)
        have h2 : fMin X * |β j₀| ≤ colNorm X j₀ * |β j₀| :=
          mul_le_mul_of_nonneg_right (fMin_le_colNorm X j₀) (abs_nonneg _)
        have h3 : empNormSq y = 2 * r * (fMin X * B) := by
          dsimp only [B]; field_simp
        have h4 : fMin X * B < fMin X * |β j₀| := mul_lt_mul_of_pos_left hj₀ hfm
        have h5 : 2 * r * (fMin X * B) < 2 * r * (fMin X * |β j₀|) :=
          mul_lt_mul_of_pos_left h4 (by positivity)
        have h6 : 2 * r * (fMin X * |β j₀|) ≤ 2 * r * ∑ j : Fin M, colNorm X j * |β j| :=
          mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
        linarith
      unfold lassoObj at hβL_le_0 ⊢
      linarith [empNormSq_nonneg (y - X.mulVec β)]

-- Greedy top-k subsets and block partition of J₀ᶜ into blocks of size m
private lemma exists_top_subset {M : ℕ} (δ : Fin M → ℝ) :
    ∀ (k : ℕ) (S : Finset (Fin M)), k ≤ S.card →
      ∃ T : Finset (Fin M), T ⊆ S ∧ T.card = k ∧ ∀ a ∈ T, ∀ b ∈ S \ T, |δ b| ≤ |δ a| := by
  intro k; induction k with
  | zero => intro S _; exact ⟨∅, Finset.empty_subset S, rfl, fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | succ k ih =>
    intro S hcard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases Finset.exists_max_image S (fun j => |δ j|) hSne with ⟨a₀, ha₀S, ha₀max⟩
    have hcard' : k ≤ (S.erase a₀).card := by rw [Finset.card_erase_of_mem ha₀S]; omega
    rcases ih (S.erase a₀) hcard' with ⟨T', hT'sub, hT'card, hT'ord⟩
    have ha₀not : a₀ ∉ T' := fun h => (Finset.mem_erase.mp (hT'sub h)).1 rfl
    refine ⟨insert a₀ T', Finset.insert_subset ha₀S (hT'sub.trans (Finset.erase_subset _ _)),
      by rw [Finset.card_insert_of_notMem ha₀not, hT'card], fun a ha b hb => ?_⟩
    rw [Finset.mem_sdiff] at hb
    have hbS : b ∈ S := hb.1
    have hbnot_ins : b ∉ insert a₀ T' := hb.2
    have hbne : b ≠ a₀ := fun h => hbnot_ins (h ▸ Finset.mem_insert_self _ _)
    have hbnotT' : b ∉ T' := fun h => hbnot_ins (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp ha with rfl | haT'
    · exact ha₀max b hbS
    · exact hT'ord a haT' b (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbne, hbS⟩, hbnotT'⟩)

private lemma exists_topOutside {M : ℕ} (J₀ : Finset (Fin M)) (m : ℕ) (δ : Fin M → ℝ) :
    ∃ J₁ : Finset (Fin M), IsTopOutside J₀ J₁ m δ := by
  have hcc : J₀ᶜ.card = M - J₀.card := by rw [Finset.card_compl, Fintype.card_fin]
  rcases exists_top_subset δ (min m (M - J₀.card)) J₀ᶜ (by rw [hcc]; exact min_le_right _ _) with
    ⟨J₁, hsub, hcard, hord⟩
  refine ⟨J₁, Finset.disjoint_left.mpr fun x hx0 hx1 => (Finset.mem_compl.mp (hsub hx1)) hx0,
    hcard, fun j hj k hk => ?_⟩
  have hk0 : k ∉ J₀ := fun h => hk (Finset.mem_union_left _ h)
  have hk1 : k ∉ J₁ := fun h => hk (Finset.mem_union_right _ h)
  exact hord j hj k (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hk0, hk1⟩)

private lemma l2Norm_block_le_l1_prev {M m : ℕ} (hm : 1 ≤ m) (δ : Fin M → ℝ)
    {A B : Finset (Fin M)} (hA : A.card = m) (hB : B.card ≤ m)
    (hord : ∀ a ∈ A, ∀ b ∈ B, |δ b| ≤ |δ a|) :
    l2Norm (restrictVec B δ) ≤ l1Norm (restrictVec A δ) / Real.sqrt (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmsq : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  have hmax : ∀ b ∈ B, |δ b| ≤ l1Norm (restrictVec A δ) / (m : ℝ) := fun b hb => by
    rw [l1Norm_restrict_eq_sum, le_div_iff₀ hm0]
    calc |δ b| * (m : ℝ) = ∑ _a ∈ A, |δ b| := by rw [Finset.sum_const, nsmul_eq_mul, hA, mul_comm]
      _ ≤ ∑ a ∈ A, |δ a| := Finset.sum_le_sum fun a ha => hord a ha b hb
  have hsq : l2NormSq (restrictVec B δ) ≤ (l1Norm (restrictVec A δ) / Real.sqrt (m : ℝ)) ^ 2 := by
    rw [l2NormSq_restrict_eq_sum, div_pow, Real.sq_sqrt (le_of_lt hm0)]
    calc ∑ b ∈ B, (δ b) ^ 2 = ∑ b ∈ B, |δ b| ^ 2 := Finset.sum_congr rfl fun b _ => (sq_abs _).symm
      _ ≤ ∑ _b ∈ B, (l1Norm (restrictVec A δ) / (m : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun b hb =>
            pow_le_pow_left₀ (abs_nonneg _) (hmax b hb) 2
      _ = (B.card : ℝ) * (l1Norm (restrictVec A δ) / (m : ℝ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (l1Norm (restrictVec A δ) / (m : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (sq_nonneg _)
      _ = (l1Norm (restrictVec A δ)) ^ 2 / (m : ℝ) := by field_simp
  exact Real.sqrt_le_iff.mpr ⟨div_nonneg (l1Norm_nonneg _) (le_of_lt hmsq), hsq⟩

-- Greedy partition of S into blocks J_0, ..., J_{K-1} (with J_0 = J₁ given!) and tail ∑_{k≥1} |δ_{J_k}|_2 ≤ |δ_S|_1 / √m
private lemma exists_tail_blocks {M m : ℕ} (hm : 1 ≤ m) (δ : Fin M → ℝ) :
    ∀ (N : ℕ) (R : Finset (Fin M)), R.card ≤ N →
      ∀ (prev : Finset (Fin M)), prev.card = m → (∀ a ∈ prev, ∀ b ∈ R, |δ b| ≤ |δ a|) →
        ∃ (L : List (Finset (Fin M))),
          (∀ B ∈ L, B ⊆ R ∧ B.card ≤ m) ∧
          L.Pairwise Disjoint ∧
          (∀ x ∈ R, ∃ B ∈ L, x ∈ B) ∧
          (L.map fun B => l2Norm (restrictVec B δ)).sum ≤
            (l1Norm (restrictVec prev δ) + l1Norm (restrictVec R δ)) / Real.sqrt (m : ℝ) := by
  intro N; induction N with
  | zero =>
    intro R hR prev _ _
    have hRe : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hR)
    subst hRe
    refine ⟨[], by simp, List.Pairwise.nil, by simp, ?_⟩
    simp only [List.map_nil, List.sum_nil]
    exact div_nonneg (add_nonneg (l1Norm_nonneg _) (l1Norm_nonneg _)) (Real.sqrt_nonneg _)
  | succ N ih =>
    intro R hR prev hprev hord
    by_cases hRm : R.card ≤ m
    · refine ⟨[R], by simp [hRm], List.pairwise_singleton _ _, fun x hx => ⟨R, List.mem_singleton_self _, hx⟩, ?_⟩
      simp only [List.map_singleton, List.sum_singleton]
      have h1 := l2Norm_block_le_l1_prev hm δ hprev hRm hord
      have hnn : 0 ≤ l1Norm (restrictVec R δ) / Real.sqrt (m : ℝ) :=
        div_nonneg (l1Norm_nonneg _) (Real.sqrt_nonneg _)
      rw [add_div]; linarith
    · push Not at hRm
      rcases exists_top_subset δ m R (le_of_lt hRm) with ⟨B₁, hB₁R, hB₁c, hB₁ord⟩
      have hrem_card : (R \ B₁).card ≤ N := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB₁R, hB₁c]; omega
      rcases ih (R \ B₁) hrem_card B₁ hB₁c hB₁ord with ⟨L', hL'mem, hL'disj, hL'cov, hL'sum⟩
      refine ⟨B₁ :: L', ?_, ?_, ?_, ?_⟩
      · intro B hB; rcases List.mem_cons.mp hB with rfl | hB'
        · exact ⟨hB₁R, le_of_eq hB₁c⟩
        · exact ⟨(hL'mem B hB').1.trans Finset.sdiff_subset, (hL'mem B hB').2⟩
      · refine List.pairwise_cons.mpr ⟨fun B hB => ?_, hL'disj⟩
        exact Finset.disjoint_left.mpr fun x hx1 hxB => (Finset.mem_sdiff.mp ((hL'mem B hB).1 hxB)).2 hx1
      · intro x hxR
        by_cases hx1 : x ∈ B₁
        · exact ⟨B₁, List.mem_cons_self, hx1⟩
        · rcases hL'cov x (Finset.mem_sdiff.mpr ⟨hxR, hx1⟩) with ⟨B, hB, hxB⟩
          exact ⟨B, List.mem_cons_of_mem _ hB, hxB⟩
      · simp only [List.map_cons, List.sum_cons]
        have hB₁_le := l2Norm_block_le_l1_prev hm δ hprev (le_of_eq hB₁c)
          (fun a ha b hb => hord a ha b (hB₁R hb))
        have hsplit : l1Norm (restrictVec B₁ δ) + l1Norm (restrictVec (R \ B₁) δ) =
            l1Norm (restrictVec R δ) := by
          rw [l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum,
            ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB₁R]
        have hsum_eq : l1Norm (restrictVec prev δ) / Real.sqrt (m : ℝ) +
            (l1Norm (restrictVec B₁ δ) + l1Norm (restrictVec (R \ B₁) δ)) / Real.sqrt (m : ℝ) =
            (l1Norm (restrictVec prev δ) + l1Norm (restrictVec R δ)) / Real.sqrt (m : ℝ) := by
          rw [hsplit, ← add_div]
        linarith

-- Immediate corollary: |δ_{J_{01}^c}|_2 ≤ |δ_{J_0^c}|_1 / √m (used in Theorems 7.1 & 7.2!)
private lemma l2Norm_tail_le_l1_div_sqrt {M s m : ℕ} (hm : 1 ≤ m) (hsm : s + m ≤ M)
    {J₀ J₁ : Finset (Fin M)} (hJ₀ : J₀.card ≤ s) (δ : Fin M → ℝ) (htop : IsTopOutside J₀ J₁ m δ) :
    l2Norm (restrictVec (J₀ ∪ J₁)ᶜ δ) ≤ l1Norm (restrictVec J₀ᶜ δ) / Real.sqrt (m : ℝ) := by
  have hJ₁c : J₁.card = m := by rw [htop.2.1]; exact min_eq_left (by omega)
  let R := (J₀ ∪ J₁)ᶜ
  have hord : ∀ a ∈ J₁, ∀ b ∈ R, |δ b| ≤ |δ a| := fun a ha b hb =>
    htop.2.2 a ha b (Finset.mem_compl.mp hb)
  rcases exists_tail_blocks hm δ R.card R le_rfl J₁ hJ₁c hord with ⟨L, hLmem, hLdisj, hLcov, hLsum⟩
  have hsplit : l1Norm (restrictVec J₁ δ) + l1Norm (restrictVec R δ) = l1Norm (restrictVec J₀ᶜ δ) := by
    rw [l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum]
    have hd : Disjoint J₁ R := Finset.disjoint_left.mpr fun x hx1 hxR =>
      (Finset.mem_compl.mp hxR) (Finset.mem_union_right _ hx1)
    rw [← Finset.sum_union hd]; congr 1; ext x
    simp only [R, Finset.mem_union, Finset.mem_compl]
    constructor
    · rintro (hx1 | hxR)
      · exact fun hx0 => Finset.disjoint_left.mp htop.1 hx0 hx1
      · exact fun hx0 => hxR (Or.inl hx0)
    · intro hx0; by_cases hx1 : x ∈ J₁
      · exact Or.inl hx1
      · exact Or.inr (fun h => h.elim hx0 hx1)
  have hl2_le_sum : l2Norm (restrictVec R δ) ≤ (L.map fun B => l2Norm (restrictVec B δ)).sum := by
    have hsq : l2NormSq (restrictVec R δ) ≤ ((L.map fun B => l2Norm (restrictVec B δ)).sum) ^ 2 := by
      have hsum_sq : l2NormSq (restrictVec R δ) = (L.map fun B => l2NormSq (restrictVec B δ)).sum := by
        have hpart : ∀ (L' : List (Finset (Fin M))), L'.Pairwise Disjoint →
            (L'.map fun B => ∑ j ∈ B, (δ j) ^ 2).sum = ∑ j ∈ L'.foldr (· ∪ ·) ∅, (δ j) ^ 2 := by
          intro L'; induction L' with
          | nil => intro _; simp
          | cons B t ih =>
            intro hp; rcases List.pairwise_cons.mp hp with ⟨hBt, htp⟩
            simp only [List.map_cons, List.sum_cons, List.foldr_cons]
            rw [ih htp, Finset.sum_union]
            refine Finset.disjoint_left.mpr fun x hxB hxt => ?_
            have hex : ∃ B' ∈ t, x ∈ B' := by
              have hmem_fold : ∀ (L' : List (Finset (Fin M))), x ∈ L'.foldr (· ∪ ·) ∅ → ∃ B' ∈ L', x ∈ B' := by
                intro L'; induction L' with
                | nil => intro h; simp at h
                | cons C u ihu =>
                  intro h; simp only [List.foldr_cons, Finset.mem_union] at h
                  rcases h with hxC | hxu
                  · exact ⟨C, List.mem_cons_self, hxC⟩
                  · rcases ihu hxu with ⟨B', hB', hxB'⟩; exact ⟨B', List.mem_cons_of_mem _ hB', hxB'⟩
              exact hmem_fold t hxt
            rcases hex with ⟨B', hB', hxB'⟩
            exact Finset.disjoint_left.mp (hBt B' hB') hxB hxB'
        have hfold : L.foldr (· ∪ ·) ∅ = R := by
          ext x; constructor
          · intro hx
            have hex : ∃ B ∈ L, x ∈ B := by
              have hmem_fold : ∀ (L' : List (Finset (Fin M))), x ∈ L'.foldr (· ∪ ·) ∅ → ∃ B' ∈ L', x ∈ B' := by
                intro L'; induction L' with
                | nil => intro h; simp at h
                | cons C u ihu =>
                  intro h; simp only [List.foldr_cons, Finset.mem_union] at h
                  rcases h with hxC | hxu
                  · exact ⟨C, List.mem_cons_self, hxC⟩
                  · rcases ihu hxu with ⟨B', hB', hxB'⟩; exact ⟨B', List.mem_cons_of_mem _ hB', hxB'⟩
              exact hmem_fold L hx
            rcases hex with ⟨B, hB, hxB⟩; exact (hLmem B hB).1 hxB
          · intro hxR; rcases hLcov x hxR with ⟨B, hB, hxB⟩
            clear hLmem hLdisj hLcov hLsum
            induction L with
            | nil => simp at hB
            | cons C u ihu =>
              simp only [List.foldr_cons, Finset.mem_union]
              rcases List.mem_cons.mp hB with rfl | hBu
              · exact Or.inl hxB
              · exact Or.inr (ihu hBu)
        rw [l2NormSq_restrict_eq_sum, ← hfold, ← hpart L hLdisj]
        congr 1; refine List.map_congr_left fun B _ => (l2NormSq_restrict_eq_sum B δ).symm
      rw [hsum_sq]
      have hgen : ∀ (xs : List ℝ), (∀ x ∈ xs, 0 ≤ x) → (xs.map (· ^ 2)).sum ≤ xs.sum ^ 2 := by
        intro xs; induction xs with
        | nil => intro _; simp
        | cons x t ih =>
          intro hnn
          have hx0 : 0 ≤ x := hnn x List.mem_cons_self
          have ht0 : 0 ≤ t.sum := List.sum_nonneg fun y hy => hnn y (List.mem_cons_of_mem _ hy)
          have iht := ih fun y hy => hnn y (List.mem_cons_of_mem _ hy)
          simp only [List.map_cons, List.sum_cons]; nlinarith
      have hmap : L.map (fun B => l2NormSq (restrictVec B δ)) =
          (L.map fun B => l2Norm (restrictVec B δ)).map (· ^ 2) := by
        rw [List.map_map]; refine List.map_congr_left fun B _ => (l2Norm_sq _).symm
      rw [hmap]
      exact hgen _ fun y hy => by
        rcases List.mem_map.mp hy with ⟨B, _, rfl⟩; exact l2Norm_nonneg _
    exact Real.sqrt_le_iff.mpr ⟨List.sum_nonneg fun y hy => by
      rcases List.mem_map.mp hy with ⟨B, _, rfl⟩; exact l2Norm_nonneg _, hsq⟩
  rw [hsplit] at hLsum
  exact hl2_le_sum.trans hLsum

-- ============================================================================
-- Part 4: Gaussian linear combinations, exact tail bound, and events A and B
-- ============================================================================

private lemma hasLaw_sum_gaussian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {σ : ℝ} {W : Fin n → Ω → ℝ} (hW : IsIIDGaussian μ σ W) (a : Fin n → ℝ) :
    ∀ s : Finset (Fin n),
      ProbabilityTheory.HasLaw (fun ω => ∑ i ∈ s, a i * W i ω)
        (ProbabilityTheory.gaussianReal 0 ⟨(∑ i ∈ s, (a i) ^ 2) * σ ^ 2,
          mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg σ)⟩) μ := by
  classical
  have hscaled_indep : ProbabilityTheory.iIndepFun (fun i ω => a i * W i ω) μ :=
    hW.1.comp (fun i x => a i * x) (fun i => measurable_const.mul measurable_id)
  have hscaled_law : ∀ i : Fin n,
      ProbabilityTheory.HasLaw (fun ω => a i * W i ω)
        (ProbabilityTheory.gaussianReal 0 ⟨(a i) ^ 2 * σ ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩) μ := by
    intro i
    have h := ProbabilityTheory.gaussianReal_const_mul (hW.2 i) (a i)
    have hlaw_eq :
        ProbabilityTheory.gaussianReal 0 ⟨(a i) ^ 2 * σ ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩ =
          ProbabilityTheory.gaussianReal (a i * 0) (⟨(a i) ^ 2, sq_nonneg _⟩ * ⟨σ ^ 2, sq_nonneg σ⟩) := by
      congr 1; ring
    rw [hlaw_eq]
    exact h
  intro s; induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, zero_mul]
    have hlaw_eq' :
        ProbabilityTheory.gaussianReal 0 ⟨0, by positivity⟩ = MeasureTheory.Measure.dirac 0 := by
      rw [show (⟨0, by positivity⟩ : NNReal) = 0 from Subtype.ext rfl]
      exact ProbabilityTheory.gaussianReal_zero_var 0
    rw [hlaw_eq']
    exact ⟨aemeasurable_const, by rw [MeasureTheory.Measure.map_const, MeasureTheory.measure_univ, one_smul]⟩
  | insert i s hi ih =>
    have hind : ProbabilityTheory.IndepFun (fun ω => ∑ j ∈ s, a j * W j ω) (fun ω => a i * W i ω) μ := by
      have h := hscaled_indep.indepFun_finsetSum_of_notMem₀ (fun j => (hscaled_law j).aemeasurable) hi
      convert h using 1
      ext ω; exact (Finset.sum_apply ω s (fun j ω => a j * W j ω)).symm
    have hadd := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hind ih (hscaled_law i)
    have hfun : (fun ω => ∑ j ∈ insert i s, a j * W j ω) =
        (fun ω => ∑ j ∈ s, a j * W j ω) + (fun ω => a i * W i ω) := by
      ext ω; simp only [Finset.sum_insert hi, Pi.add_apply]; ring
    have hlaw_eq :
        ProbabilityTheory.gaussianReal 0 ⟨(∑ j ∈ insert i s, (a j) ^ 2) * σ ^ 2,
          mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg σ)⟩ =
          ProbabilityTheory.gaussianReal (0 + 0)
            (⟨(∑ j ∈ s, (a j) ^ 2) * σ ^ 2, mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg σ)⟩ +
             ⟨(a i) ^ 2 * σ ^ 2, mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩) := by
      congr 1
      · ring
      · apply Subtype.ext
        change (∑ j ∈ insert i s, (a j) ^ 2) * σ ^ 2 = (∑ j ∈ s, (a j) ^ 2) * σ ^ 2 + (a i) ^ 2 * σ ^ 2
        rw [Finset.sum_insert hi]; ring
    rw [hfun, hlaw_eq]
    exact ⟨ih.aemeasurable.add (hscaled_law i).aemeasurable, hadd⟩

private lemma gaussianReal_abs_ge_le {v : NNReal} (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.gaussianReal 0 v).real { x : ℝ | t ≤ |x| } ≤
      Real.exp (-(t ^ 2) / (2 * (v : ℝ))) := by
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let P := ProbabilityTheory.gaussianReal 0 v
  have hsym : ∀ s : Set ℝ, MeasurableSet s → P.real (Neg.neg ⁻¹' s) = P.real s := fun s hs => by
    have hmap : P.map (fun x => -x) = P := by
      simpa [P] using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := v)
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
    congr 1
    rw [← MeasureTheory.Measure.map_apply measurable_neg hs, hmap]
  have hsplit : { x : ℝ | t ≤ |x| } = Set.Ici t ∪ Set.Iic (-t) := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs]
    constructor
    · rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith)]
    · rintro (h | h) <;> [exact Or.inl h; exact Or.inr (by linarith)]
  have hneg_Ici : Neg.neg ⁻¹' Set.Ici t = Set.Iic (-t) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]; constructor <;> intro h <;> linarith
  have hle2 : P.real { x : ℝ | t ≤ |x| } ≤ 2 * P.real (Set.Ici t) := by
    rw [hsplit]
    have hu := MeasureTheory.measureReal_union_le (μ := P) (Set.Ici t) (Set.Iic (-t))
    have h2 : P.real (Set.Iic (-t)) = P.real (Set.Ici t) := by
      rw [← hneg_Ici, hsym (Set.Ici t) measurableSet_Ici]
    linarith
  have hhalf : P.real (Set.Ici 0) = 1 / 2 := by
    have hunion : Set.Ici (0 : ℝ) ∪ Set.Iio 0 = Set.univ := Set.Ici_union_Iio
    have hdisj : Disjoint (Set.Ici (0 : ℝ)) (Set.Iio 0) := Set.disjoint_left.mpr fun x h1 h2 => by
      simp at h1 h2; linarith
    have hadd : P.real (Set.Ici 0) + P.real (Set.Iio 0) = 1 := by
      rw [← MeasureTheory.measureReal_union hdisj measurableSet_Iio, hunion]
      simp [P]
    have h0null : P.real {0} = 0 := by
      dsimp only [P]
      rw [MeasureTheory.measureReal_def, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv]
      simp
    have hIic : P.real (Set.Iic 0) = P.real (Set.Iio 0) := by
      have heq : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by
        ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]
        exact le_iff_lt_or_eq
      rw [heq, MeasureTheory.measureReal_union (Set.disjoint_singleton_right.mpr (by simp))
        (measurableSet_singleton 0), h0null, add_zero]
    have hsym0 : P.real (Set.Iic 0) = P.real (Set.Ici 0) := by
      have : Neg.neg ⁻¹' Set.Ici (0 : ℝ) = Set.Iic 0 := by ext x; simp
      rw [← this, hsym _ measurableSet_Ici]
    linarith
  have hIci_le : P.real (Set.Ici t) ≤ Real.exp (-(t ^ 2) / (2 * (v : ℝ))) * P.real (Set.Ici 0) := by
    dsimp only [P]
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
        ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv (Set.Ici t),
        ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv (Set.Ici 0),
        ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg measurableSet_Ici fun x _ =>
          ProbabilityTheory.gaussianPDFReal_nonneg 0 v x),
        ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg measurableSet_Ici fun x _ =>
          ProbabilityTheory.gaussianPDFReal_nonneg 0 v x)]
    have hpt : ∀ x ∈ Set.Ici t,
        ProbabilityTheory.gaussianPDFReal 0 v x ≤
          Real.exp (-(t ^ 2) / (2 * (v : ℝ))) * ProbabilityTheory.gaussianPDFReal 0 v (x - t) := by
      intro x hx
      rw [Set.mem_Ici] at hx
      simp only [ProbabilityTheory.gaussianPDFReal_def, sub_zero]
      have hmul : Real.exp (-(t ^ 2) / (2 * (v : ℝ))) *
            ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - t) ^ 2 / (2 * (v : ℝ)))) =
          (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
            Real.exp ((-(t ^ 2) - (x - t) ^ 2) / (2 * (v : ℝ))) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      rw [hmul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hint1 : MeasureTheory.IntegrableOn (ProbabilityTheory.gaussianPDFReal 0 v) (Set.Ici t) :=
      (ProbabilityTheory.integrable_gaussianPDFReal 0 v).integrableOn
    have hint2 : MeasureTheory.IntegrableOn
        (fun x => Real.exp (-(t ^ 2) / (2 * (v : ℝ))) * ProbabilityTheory.gaussianPDFReal 0 v (x - t))
        (Set.Ici t) := by
      refine MeasureTheory.Integrable.const_mul ?_ _
      exact ((ProbabilityTheory.integrable_gaussianPDFReal 0 v).comp_sub_right t).integrableOn
    have hmono := MeasureTheory.setIntegral_mono_on hint1 hint2 measurableSet_Ici hpt
    rw [MeasureTheory.integral_const_mul] at hmono
    have hshift : ∫ x in Set.Ici t, ProbabilityTheory.gaussianPDFReal 0 v (x - t) =
        ∫ u in Set.Ici 0, ProbabilityTheory.gaussianPDFReal 0 v u := by
      have hcomp := MeasureTheory.integral_sub_right_eq_self (μ := MeasureTheory.volume)
        (fun u => Set.indicator (Set.Ici 0) (ProbabilityTheory.gaussianPDFReal 0 v) u) t
      simp only [← MeasureTheory.integral_indicator measurableSet_Ici]
      rw [← hcomp]
      congr 1; ext x; by_cases hx : t ≤ x
      · simp [Set.indicator, hx, show (0 : ℝ) ≤ x - t by linarith]
      · simp [Set.indicator, hx, show ¬ ((0 : ℝ) ≤ x - t) by linarith]
    rw [hshift] at hmono; exact hmono
  rw [hhalf] at hIci_le; linarith

-- Core probability event bound: P(∀ j, |X_j^T W / n| ≤ c * r * colNorm X j) ≥ 1 - M * exp(-n (c r)^2 / (2 σ^2))
private lemma prob_noise_event {n M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (hn : 1 ≤ n) (hM : 2 ≤ M) {σ c r : ℝ} (hσ : 0 < σ) (hc : 0 < c) (hr : 0 < r)
    (X : Matrix (Fin n) (Fin M) ℝ) (hcol : ∀ j : Fin M, 0 < colNorm X j)
    {W : Fin n → Ω → ℝ} (hW : IsIIDGaussian μ σ W) :
    1 - (M : ℝ) * Real.exp (-((n : ℝ) * (c * r) ^ 2) / (2 * σ ^ 2)) ≤
      μ.real { ω | ∀ j : Fin M, |dotProduct (fun i => X i j) (fun i => W i ω) / (n : ℝ)| ≤ c * r * colNorm X j } := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let E : Fin M → Set Ω := fun j =>
    { ω | c * r * colNorm X j < |dotProduct (fun i => X i j) (fun i => W i ω) / (n : ℝ)| }
  let good : Set Ω :=
    { ω | ∀ j : Fin M, |dotProduct (fun i => X i j) (fun i => W i ω) / (n : ℝ)| ≤ c * r * colNorm X j }
  have hcompl : goodᶜ = ⋃ j : Fin M, E j := by
    ext ω; simp only [good, E, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_iUnion, not_forall, not_le]
  have hE_le : ∀ j : Fin M, μ.real (E j) ≤ Real.exp (-((n : ℝ) * (c * r) ^ 2) / (2 * σ ^ 2)) := by
    intro j
    let a : Fin n → ℝ := fun i => X i j / (n : ℝ)
    have hlaw := hasLaw_sum_gaussian μ hW a Finset.univ
    have hsum_eq : (fun ω => dotProduct (fun i => X i j) (fun i => W i ω) / (n : ℝ)) =
        (fun ω => ∑ i : Fin n, a i * W i ω) := by
      ext ω; simp only [dotProduct, a, Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    have ha_sq : (∑ i : Fin n, (a i) ^ 2) * σ ^ 2 = (colNorm X j) ^ 2 * σ ^ 2 / (n : ℝ) := by
      have hcn : (colNorm X j) ^ 2 = (∑ i : Fin n, (X i j) ^ 2) / (n : ℝ) := empNorm_sq _
      simp only [a, div_pow, ← Finset.sum_div, hcn]; field_simp
    let v : NNReal := ⟨(∑ i : Fin n, (a i) ^ 2) * σ ^ 2,
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg σ)⟩
    have hv_val : (v : ℝ) = (colNorm X j) ^ 2 * σ ^ 2 / (n : ℝ) := ha_sq
    have hv_ne : v ≠ 0 := by
      intro h0; have : (v : ℝ) = 0 := congrArg (Subtype.val : NNReal → ℝ) h0
      rw [hv_val] at this
      have hpos : 0 < (colNorm X j) ^ 2 * σ ^ 2 / (n : ℝ) := by have := hcol j; positivity
      linarith
    have hsub : E j ⊆ (fun ω => ∑ i : Fin n, a i * W i ω) ⁻¹' { x : ℝ | c * r * colNorm X j ≤ |x| } := by
      intro ω hω; simp only [E, Set.mem_setOf_eq, Set.mem_preimage] at hω ⊢
      rw [← congrFun hsum_eq ω]; exact le_of_lt hω
    have hmeas_set : MeasurableSet { x : ℝ | c * r * colNorm X j ≤ |x| } :=
      measurableSet_le measurable_const measurable_abs
    have hmap_eq : μ.real ((fun ω => ∑ i : Fin n, a i * W i ω) ⁻¹' { x : ℝ | c * r * colNorm X j ≤ |x| }) =
        (ProbabilityTheory.gaussianReal 0 v).real { x : ℝ | c * r * colNorm X j ≤ |x| } := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
      congr 1
      rw [← hlaw.map_eq, MeasureTheory.Measure.map_apply_of_aemeasurable hlaw.aemeasurable hmeas_set]
    have hmono := MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top μ _)
    rw [hmap_eq] at hmono
    have htail := gaussianReal_abs_ge_le hv_ne (by have := hcol j; positivity : 0 ≤ c * r * colNorm X j)
    have hexp_eq : -((c * r * colNorm X j) ^ 2) / (2 * (v : ℝ)) =
        -((n : ℝ) * (c * r) ^ 2) / (2 * σ ^ 2) := by
      rw [hv_val]; have hcj := ne_of_gt (hcol j); field_simp
    rw [hexp_eq] at htail
    exact hmono.trans htail
  have huniv : (1 : ℝ) ≤ μ.real good + μ.real goodᶜ := by
    have h1 : (1 : ℝ) = μ.real Set.univ := by simp
    rw [h1, ← Set.union_compl_self good]
    exact MeasureTheory.measureReal_union_le good goodᶜ
  have hcompl_le : μ.real goodᶜ ≤ (M : ℝ) * Real.exp (-((n : ℝ) * (c * r) ^ 2) / (2 * σ ^ 2)) := by
    rw [hcompl]
    have hbiu : (⋃ j : Fin M, E j) = ⋃ j ∈ (Finset.univ : Finset (Fin M)), E j := by ext ω; simp
    rw [hbiu]
    calc μ.real (⋃ j ∈ (Finset.univ : Finset (Fin M)), E j)
        ≤ ∑ j ∈ (Finset.univ : Finset (Fin M)), μ.real (E j) :=
          MeasureTheory.measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin M)), Real.exp (-((n : ℝ) * (c * r) ^ 2) / (2 * σ ^ 2)) :=
          Finset.sum_le_sum fun j _ => hE_le j
      _ = (M : ℝ) * Real.exp (-((n : ℝ) * (c * r) ^ 2) / (2 * σ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

private lemma lassoR_pos {n M : ℕ} {A σ : ℝ} (hn : 1 ≤ n) (hM : 2 ≤ M) (hA : 0 < A) (hσ : 0 < σ) :
    0 < lassoR n M A σ := by
  unfold lassoR
  have hlog : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

private lemma lassoR_sq {n M : ℕ} {A σ : ℝ} (hn : 1 ≤ n) (hM : 2 ≤ M) :
    (lassoR n M A σ) ^ 2 = A ^ 2 * σ ^ 2 * (Real.log (M : ℝ) / (n : ℝ)) := by
  unfold lassoR
  have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlog hn0)]

private lemma prob_eventA {n M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (hn : 1 ≤ n) (hM : 2 ≤ M) {σ A : ℝ} (hσ : 0 < σ) (hA : 0 < A)
    (X : Matrix (Fin n) (Fin M) ℝ) (hcol : ∀ j : Fin M, 0 < colNorm X j)
    {W : Fin n → Ω → ℝ} (hW : IsIIDGaussian μ σ W) :
    1 - (M : ℝ) ^ (1 - A ^ 2 / 8) ≤
      μ.real { ω | ∀ j : Fin M,
        |dotProduct (fun i => X i j) (fun i => W i ω) / (n : ℝ)| ≤ (1 / 2) * lassoR n M A σ * colNorm X j } := by
  have hr := lassoR_pos hn hM hA hσ
  have h := prob_noise_event μ hn hM hσ (by norm_num : (0 : ℝ) < 1 / 2) hr X hcol hW
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow_eq : (M : ℝ) * Real.exp (-((n : ℝ) * ((1 / 2) * lassoR n M A σ) ^ 2) / (2 * σ ^ 2)) =
      (M : ℝ) ^ (1 - A ^ 2 / 8) := by
    rw [mul_pow, lassoR_sq hn hM]
    have hexp_arg : -((n : ℝ) * ((1 / 2 : ℝ) ^ 2 * (A ^ 2 * σ ^ 2 * (Real.log (M : ℝ) / (n : ℝ))))) / (2 * σ ^ 2) =
        -(A ^ 2 / 8) * Real.log (M : ℝ) := by
      have hσne := ne_of_gt hσ; have hnne := ne_of_gt hn0; field_simp; ring
    rw [hexp_arg, Real.rpow_def_of_pos hMpos]
    calc (M : ℝ) * Real.exp (-(A ^ 2 / 8) * Real.log (M : ℝ))
        = Real.exp (Real.log (M : ℝ)) * Real.exp (-(A ^ 2 / 8) * Real.log (M : ℝ)) := by
          rw [Real.exp_log hMpos]
      _ = Real.exp (Real.log (M : ℝ) * (1 - A ^ 2 / 8)) := by rw [← Real.exp_add]; congr 1; ring
  rw [hpow_eq] at h; exact h

private lemma prob_eventB {n M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (hn : 1 ≤ n) (hM : 2 ≤ M) {σ A : ℝ} (hσ : 0 < σ) (hA : 0 < A)
    (X : Matrix (Fin n) (Fin M) ℝ) (hcol : ∀ j : Fin M, 0 < colNorm X j)
    {W : Fin n → Ω → ℝ} (hW : IsIIDGaussian μ σ W) :
    1 - (M : ℝ) ^ (1 - A ^ 2 / 2) ≤
      μ.real { ω | ∀ j : Fin M,
        |dotProduct (fun i => X i j) (fun i => W i ω) / (n : ℝ)| ≤ lassoR n M A σ * colNorm X j } := by
  have hr := lassoR_pos hn hM hA hσ
  have h := prob_noise_event μ hn hM hσ one_pos hr X hcol hW
  simp only [one_mul] at h
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow_eq : (M : ℝ) * Real.exp (-((n : ℝ) * (lassoR n M A σ) ^ 2) / (2 * σ ^ 2)) =
      (M : ℝ) ^ (1 - A ^ 2 / 2) := by
    rw [lassoR_sq hn hM]
    have hexp_arg : -((n : ℝ) * (A ^ 2 * σ ^ 2 * (Real.log (M : ℝ) / (n : ℝ)))) / (2 * σ ^ 2) =
        -(A ^ 2 / 2) * Real.log (M : ℝ) := by
      have hσne := ne_of_gt hσ; have hnne := ne_of_gt hn0; field_simp
    rw [hexp_arg, Real.rpow_def_of_pos hMpos]
    calc (M : ℝ) * Real.exp (-(A ^ 2 / 2) * Real.log (M : ℝ))
        = Real.exp (Real.log (M : ℝ)) * Real.exp (-(A ^ 2 / 2) * Real.log (M : ℝ)) := by
          rw [Real.exp_log hMpos]
      _ = Real.exp (Real.log (M : ℝ) * (1 - A ^ 2 / 2)) := by rw [← Real.exp_add]; congr 1; ring
  rw [hpow_eq] at h; exact h

-- ============================================================================
-- Part 5A: Restricted Eigenvalue helpers + Lemma 4.1, Lemma B.1, Cor B.2, Lemma B.3
-- ============================================================================

private lemma restrictVec_ne_zero_of_cone {M : ℕ} {J₀ : Finset (Fin M)} {δ : Fin M → ℝ}
    {c₀ : ℝ} (hδ : δ ≠ 0) (hcone : l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ)) :
    restrictVec J₀ δ ≠ 0 := by
  intro h0
  have h1 : l1Norm (restrictVec J₀ δ) = 0 := by rw [h0]; simp [l1Norm]
  rw [h1, mul_zero] at hcone
  have h2 : l1Norm (restrictVec J₀ᶜ δ) = 0 := le_antisymm hcone (l1Norm_nonneg _)
  have hsum := l1Norm_restrict_add_compl J₀ δ
  have hpos := l1Norm_pos_of_ne_zero hδ
  linarith

private lemma kappaRE_mul_le {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) {s c₀ : ℝ}
    {J₀ : Finset (Fin M)} {δ : Fin M → ℝ}
    (hJ₀ : (J₀.card : ℝ) ≤ s) (hcone : l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ)) :
    kappaRE X s c₀ * l2Norm (restrictVec J₀ δ) ≤ empNorm (X.mulVec δ) := by
  by_cases hδ : δ = 0
  · subst hδ; simp [restrictVec, l2Norm, l2NormSq, empNorm, empNormSq]
  · have hJ₀nz : restrictVec J₀ δ ≠ 0 := restrictVec_ne_zero_of_cone hδ hcone
    have hpos : 0 < l2Norm (restrictVec J₀ δ) := l2Norm_pos_of_ne_zero hJ₀nz
    have hbdd : BddBelow { t : ℝ | ∃ (J₀ : Finset (Fin M)) (δ : Fin M → ℝ),
        (J₀.card : ℝ) ≤ s ∧ δ ≠ 0 ∧ l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ) ∧
        t = empNorm (X.mulVec δ) / l2Norm (restrictVec J₀ δ) } := by
      refine ⟨0, ?_⟩
      rintro _ ⟨_, _, _, _, _, rfl⟩
      exact div_nonneg (empNorm_nonneg _) (l2Norm_nonneg _)
    have hle : kappaRE X s c₀ ≤ empNorm (X.mulVec δ) / l2Norm (restrictVec J₀ δ) :=
      csInf_le hbdd ⟨J₀, δ, hJ₀, hδ, hcone, rfl⟩
    exact (le_div_iff₀ hpos).mp hle

private lemma kappaREm_mul_le {n M s m : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) {c₀ : ℝ}
    {J₀ J₁ : Finset (Fin M)} {δ : Fin M → ℝ}
    (hJ₀ : J₀.card ≤ s) (htop : IsTopOutside J₀ J₁ m δ)
    (hcone : l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ)) :
    kappaREm X s m c₀ * l2Norm (restrictVec (J₀ ∪ J₁) δ) ≤ empNorm (X.mulVec δ) := by
  by_cases hδ : δ = 0
  · subst hδ; simp [restrictVec, l2Norm, l2NormSq, empNorm, empNormSq]
  · have hJ₀nz : restrictVec J₀ δ ≠ 0 := restrictVec_ne_zero_of_cone hδ hcone
    have hpos : 0 < l2Norm (restrictVec (J₀ ∪ J₁) δ) :=
      lt_of_lt_of_le (l2Norm_pos_of_ne_zero hJ₀nz) (l2Norm_restrict_mono Finset.subset_union_left δ)
    have hbdd : BddBelow { t : ℝ | ∃ (J₀ J₁ : Finset (Fin M)) (δ : Fin M → ℝ),
        J₀.card ≤ s ∧ IsTopOutside J₀ J₁ m δ ∧ δ ≠ 0 ∧
        l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ) ∧
        t = empNorm (X.mulVec δ) / l2Norm (restrictVec (J₀ ∪ J₁) δ) } := by
      refine ⟨0, ?_⟩
      rintro _ ⟨_, _, _, _, _, _, _, rfl⟩
      exact div_nonneg (empNorm_nonneg _) (l2Norm_nonneg _)
    have hle : kappaREm X s m c₀ ≤ empNorm (X.mulVec δ) / l2Norm (restrictVec (J₀ ∪ J₁) δ) :=
      csInf_le hbdd ⟨J₀, J₁, δ, hJ₀, htop, hδ, hcone, rfl⟩
    exact (le_div_iff₀ hpos).mp hle

private lemma kappaRE_nonempty {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) {s c₀ : ℝ}
    (hM : 1 ≤ M) (hs : 1 ≤ s) (hc₀ : 0 ≤ c₀) :
    { t : ℝ | ∃ (J₀ : Finset (Fin M)) (δ : Fin M → ℝ),
      (J₀.card : ℝ) ≤ s ∧ δ ≠ 0 ∧ l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ) ∧
      t = empNorm (X.mulVec δ) / l2Norm (restrictVec J₀ δ) }.Nonempty := by
  classical
  let j₀ : Fin M := ⟨0, by omega⟩
  let J₀ : Finset (Fin M) := {j₀}
  let δ : Fin M → ℝ := Pi.single j₀ 1
  have hδ : δ ≠ 0 := fun h => by have := congrFun h j₀; simp [δ] at this
  have hcone : l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ) := by
    rw [l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum]
    have hL : ∑ j ∈ J₀ᶜ, |δ j| = 0 := Finset.sum_eq_zero fun j hj => by
      have hne : j ≠ j₀ := fun h => (Finset.mem_compl.mp hj) (h ▸ Finset.mem_singleton_self j₀)
      simp [δ, Pi.single_eq_of_ne hne]
    rw [hL]; exact mul_nonneg hc₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  exact ⟨empNorm (X.mulVec δ) / l2Norm (restrictVec J₀ δ), J₀, δ, by simp [J₀]; exact hs, hδ, hcone, rfl⟩

private lemma kappaREm_le_kappaRE {n M s m : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) {c₀ : ℝ}
    (hM : 1 ≤ M) (hs : 1 ≤ s) (hc₀ : 0 ≤ c₀) :
    kappaREm X s m c₀ ≤ kappaRE X (s : ℝ) c₀ := by
  refine le_csInf (kappaRE_nonempty X hM (by exact_mod_cast hs) hc₀) ?_
  rintro _ ⟨J₀, δ, hJ₀, hδ, hcone, rfl⟩
  have hJ₀' : J₀.card ≤ s := by exact_mod_cast hJ₀
  rcases exists_topOutside J₀ m δ with ⟨J₁, htop⟩
  have hJ₀nz : restrictVec J₀ δ ≠ 0 := restrictVec_ne_zero_of_cone hδ hcone
  have hpos0 : 0 < l2Norm (restrictVec J₀ δ) := l2Norm_pos_of_ne_zero hJ₀nz
  have hle_den : l2Norm (restrictVec J₀ δ) ≤ l2Norm (restrictVec (J₀ ∪ J₁) δ) :=
    l2Norm_restrict_mono Finset.subset_union_left δ
  have hstep : kappaREm X s m c₀ * l2Norm (restrictVec (J₀ ∪ J₁) δ) ≤ empNorm (X.mulVec δ) :=
    kappaREm_mul_le X hJ₀' htop hcone
  have hkm0 : 0 ≤ kappaREm X s m c₀ := by
    unfold kappaREm
    by_cases hne : { t : ℝ | ∃ (J₀ J₁ : Finset (Fin M)) (δ : Fin M → ℝ),
        J₀.card ≤ s ∧ IsTopOutside J₀ J₁ m δ ∧ δ ≠ 0 ∧
        l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ) ∧
        t = empNorm (X.mulVec δ) / l2Norm (restrictVec (J₀ ∪ J₁) δ) }.Nonempty
    · refine le_csInf hne ?_; rintro _ ⟨_, _, _, _, _, _, _, rfl⟩; exact div_nonneg (empNorm_nonneg _) (l2Norm_nonneg _)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
  rw [le_div_iff₀ hpos0]
  exact (mul_le_mul_of_nonneg_left hle_den hkm0).trans hstep

private lemma kappaRE_antitone {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ)
    {s₁ s₂ c₁ c₂ : ℝ} (hM : 1 ≤ M) (hs₁ : 1 ≤ s₁) (hs : s₁ ≤ s₂) (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) :
    kappaRE X s₂ c₂ ≤ kappaRE X s₁ c₁ := by
  refine le_csInf (kappaRE_nonempty X hM hs₁ hc₁) ?_
  rintro _ ⟨J₀, δ, hJ₀, hδ, hcone, rfl⟩
  have hcone2 : l1Norm (restrictVec J₀ᶜ δ) ≤ c₂ * l1Norm (restrictVec J₀ δ) :=
    hcone.trans (mul_le_mul_of_nonneg_right hc (l1Norm_nonneg _))
  have hpos : 0 < l2Norm (restrictVec J₀ δ) := l2Norm_pos_of_ne_zero (restrictVec_ne_zero_of_cone hδ hcone)
  exact (le_div_iff₀ hpos).mpr (kappaRE_mul_le X (hJ₀.trans hs) hcone2)

-- Helpers for Lemma 4.1 (phiMinK, phiMaxK, thetaCorr, orthogonal projection)
private lemma phiMinK_mul_le {n M u : ℕ} (X : Matrix (Fin n) (Fin M) ℝ)
    {x : Fin M → ℝ} (hx : x ≠ 0) (hsp : sparsity x ≤ u) :
    phiMinK X u * l2NormSq x ≤ quadForm X x := by
  have hx2 : 0 < l2NormSq x := l2NormSq_pos_of_ne_zero hx
  have hsp1 : 1 ≤ sparsity x := by
    have hex : ∃ j, x j ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
    rcases hex with ⟨j, hj⟩
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hbdd : BddBelow { t : ℝ | ∃ y : Fin M → ℝ, 1 ≤ sparsity y ∧ sparsity y ≤ u ∧
      t = quadForm X y / l2NormSq y } := ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact div_nonneg (empNormSq_nonneg _) (l2NormSq_nonneg _)⟩
  have hle : phiMinK X u ≤ quadForm X x / l2NormSq x := csInf_le hbdd ⟨x, hsp1, hsp, rfl⟩
  exact (le_div_iff₀ hx2).mp hle

private lemma quadForm_le_phiMaxK_mul {n M u : ℕ} (X : Matrix (Fin n) (Fin M) ℝ)
    {x : Fin M → ℝ} (hsp : sparsity x ≤ u) :
    quadForm X x ≤ phiMaxK X u * l2NormSq x := by
  by_cases hx : x = 0
  · subst hx; simp [quadForm, empNormSq, l2NormSq]
  · have hx2 : 0 < l2NormSq x := l2NormSq_pos_of_ne_zero hx
    have hsp1 : 1 ≤ sparsity x := by
      have hex : ∃ j, x j ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
      rcases hex with ⟨j, hj⟩
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    rcases quadForm_le_bdd X with ⟨B, hB⟩
    have hbdd : BddAbove (insert (0 : ℝ) { t : ℝ | ∃ y : Fin M → ℝ, 1 ≤ sparsity y ∧ sparsity y ≤ u ∧
        t = quadForm X y / l2NormSq y }) := by
      refine ⟨max 0 B, ?_⟩
      rintro _ (rfl | ⟨y, hy1, _, rfl⟩)
      · exact le_max_left 0 B
      · have hyne : y ≠ 0 := by
          intro h0; subst h0; simp [sparsity, support] at hy1
        exact (hB y hyne).trans (le_max_right 0 B)
    have hle : quadForm X x / l2NormSq x ≤ phiMaxK X u :=
      le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨x, hsp1, hsp, rfl⟩)
    exact (div_le_iff₀ hx2).mp hle

private lemma phiMaxK_nonneg {n M u : ℕ} (X : Matrix (Fin n) (Fin M) ℝ) : 0 ≤ phiMaxK X u := by
  rcases quadForm_le_bdd X with ⟨B, hB⟩
  have hbdd : BddAbove (insert (0 : ℝ) { t : ℝ | ∃ y : Fin M → ℝ, 1 ≤ sparsity y ∧ sparsity y ≤ u ∧
      t = quadForm X y / l2NormSq y }) := by
    refine ⟨max 0 B, ?_⟩
    rintro _ (rfl | ⟨y, hy1, _, rfl⟩)
    · exact le_max_left 0 B
    · have hyne : y ≠ 0 := fun h0 => by subst h0; simp [sparsity, support] at hy1
      exact (hB y hyne).trans (le_max_right 0 B)
  exact le_csSup hbdd (Set.mem_insert 0 _)

private lemma thetaCorr_bdd {n M m₁ m₂ : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin M) ℝ) :
    BddAbove (insert (0 : ℝ) { t : ℝ |
      ∃ (I₁ I₂ : Finset (Fin M)) (c₁ c₂ : Fin M → ℝ),
        Disjoint I₁ I₂ ∧ I₁.card ≤ m₁ ∧ I₂.card ≤ m₂ ∧
        support c₁ ⊆ I₁ ∧ support c₂ ⊆ I₂ ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
        t = dotProduct (X.mulVec c₁) (X.mulVec c₂) / ((n : ℝ) * l2Norm c₁ * l2Norm c₂) }) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨phiMax X, ?_⟩
  rintro _ (rfl | ⟨I₁, I₂, c₁, c₂, _, _, _, _, _, hc₁, hc₂, rfl⟩)
  · exact phiMax_nonneg X
  · have h1 := l2Norm_pos_of_ne_zero hc₁
    have h2 := l2Norm_pos_of_ne_zero hc₂
    rw [div_le_iff₀ (by positivity)]
    have hcs : (dotProduct (X.mulVec c₁) (X.mulVec c₂)) ^ 2 ≤
        l2NormSq (X.mulVec c₁) * l2NormSq (X.mulVec c₂) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (X.mulVec c₁) (X.mulVec c₂)
    have hdot : dotProduct (X.mulVec c₁) (X.mulVec c₂) ≤ l2Norm (X.mulVec c₁) * l2Norm (X.mulVec c₂) := by
      unfold l2Norm; rw [← Real.sqrt_mul (l2NormSq_nonneg _)]
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt hcs)
    have hq1 : l2Norm (X.mulVec c₁) ≤ Real.sqrt ((n : ℝ) * phiMax X) * l2Norm c₁ := by
      unfold l2Norm; rw [← Real.sqrt_mul (by have := phiMax_nonneg X; positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hqf : l2NormSq (X.mulVec c₁) / (n : ℝ) ≤ phiMax X * l2NormSq c₁ :=
        quadForm_le_phiMax_mul_l2NormSq X c₁
      have := (div_le_iff₀ hn0).mp hqf; linarith
    have hq2 : l2Norm (X.mulVec c₂) ≤ Real.sqrt ((n : ℝ) * phiMax X) * l2Norm c₂ := by
      unfold l2Norm; rw [← Real.sqrt_mul (by have := phiMax_nonneg X; positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hqf : l2NormSq (X.mulVec c₂) / (n : ℝ) ≤ phiMax X * l2NormSq c₂ :=
        quadForm_le_phiMax_mul_l2NormSq X c₂
      have := (div_le_iff₀ hn0).mp hqf; linarith
    have hprod := mul_le_mul hq1 hq2 (l2Norm_nonneg _) (by positivity)
    have hsq : Real.sqrt ((n : ℝ) * phiMax X) * l2Norm c₁ * (Real.sqrt ((n : ℝ) * phiMax X) * l2Norm c₂) =
        phiMax X * ((n : ℝ) * l2Norm c₁ * l2Norm c₂) := by
      have hpm : 0 ≤ (n : ℝ) * phiMax X := mul_nonneg (le_of_lt hn0) (phiMax_nonneg X)
      calc _ = (Real.sqrt ((n : ℝ) * phiMax X) * Real.sqrt ((n : ℝ) * phiMax X)) * (l2Norm c₁ * l2Norm c₂) := by ring
        _ = ((n : ℝ) * phiMax X) * (l2Norm c₁ * l2Norm c₂) := by rw [Real.mul_self_sqrt hpm]
        _ = _ := by ring
    linarith

private lemma thetaCorr_nonneg {n M m₁ m₂ : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin M) ℝ) :
    0 ≤ thetaCorr X m₁ m₂ :=
  le_csSup (thetaCorr_bdd hn X) (Set.mem_insert 0 _)

private lemma abs_dot_le_thetaCorr {n M m₁ m₂ : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin M) ℝ)
    {I₁ I₂ : Finset (Fin M)} {c₁ c₂ : Fin M → ℝ}
    (hd : Disjoint I₁ I₂) (h1 : I₁.card ≤ m₁) (h2 : I₂.card ≤ m₂)
    (hs1 : support c₁ ⊆ I₁) (hs2 : support c₂ ⊆ I₂) :
    |dotProduct (X.mulVec c₁) (X.mulVec c₂)| ≤ thetaCorr X m₁ m₂ * ((n : ℝ) * l2Norm c₁ * l2Norm c₂) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hc₁ : c₁ = 0
  · subst hc₁; simp [l2Norm, l2NormSq]
  by_cases hc₂ : c₂ = 0
  · subst hc₂; simp [l2Norm, l2NormSq]
  have hpos : 0 < (n : ℝ) * l2Norm c₁ * l2Norm c₂ := by
    have := l2Norm_pos_of_ne_zero hc₁; have := l2Norm_pos_of_ne_zero hc₂; positivity
  rw [abs_le]; constructor
  · have hneg_supp : support (-c₁) ⊆ I₁ := fun j hj => by
      apply hs1; simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, neg_ne_zero] at hj ⊢; exact hj
    have hneg_l2 : l2Norm (-c₁) = l2Norm c₁ := by
      unfold l2Norm l2NormSq; congr 1; refine Finset.sum_congr rfl fun j _ => by simp
    have hle : dotProduct (X.mulVec (-c₁)) (X.mulVec c₂) / ((n : ℝ) * l2Norm (-c₁) * l2Norm c₂) ≤ thetaCorr X m₁ m₂ :=
      le_csSup (thetaCorr_bdd hn X) (Set.mem_insert_of_mem 0
        ⟨I₁, I₂, -c₁, c₂, hd, h1, h2, hneg_supp, hs2, neg_ne_zero.mpr hc₁, hc₂, rfl⟩)
    rw [hneg_l2, Matrix.mulVec_neg, neg_dotProduct, div_le_iff₀ hpos] at hle
    linarith
  · have hle : dotProduct (X.mulVec c₁) (X.mulVec c₂) / ((n : ℝ) * l2Norm c₁ * l2Norm c₂) ≤ thetaCorr X m₁ m₂ :=
      le_csSup (thetaCorr_bdd hn X) (Set.mem_insert_of_mem 0
        ⟨I₁, I₂, c₁, c₂, hd, h1, h2, hs1, hs2, hc₁, hc₂, rfl⟩)
    exact (div_le_iff₀ hpos).mp hle

private lemma norm_toLp_eq_l2Norm {n : ℕ} (v : Fin n → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ = l2Norm v := by
  rw [EuclideanSpace.norm_eq]; unfold l2Norm l2NormSq
  congr 1; refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]

private lemma mulVec_restrict_mem_colSpan {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ)
    (J : Finset (Fin M)) (x : Fin M → ℝ) :
    WithLp.toLp 2 (X.mulVec (restrictVec J x)) ∈ colSpanSubmodule X J := by
  have hlin : WithLp.toLp 2 (X.mulVec (restrictVec J x)) =
      ∑ j ∈ J, x j • (WithLp.toLp 2 (fun i : Fin n => X i j) : EuclideanSpace ℝ (Fin n)) := by
    ext i
    simp only [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, restrictVec, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have h1 : ∑ j : Fin M, X i j * (if j ∈ J then x j else 0) =
        ∑ j : Fin M, if j ∈ J then x j * X i j else 0 :=
      Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [h1, ← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Fin M)).filter (· ∈ J) = J := by ext j; simp
    rw [hfilt]
  rw [hlin]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ (x j) ?_
  exact Submodule.subset_span ⟨j, hj, rfl⟩

private lemma projColSpanNorm_le_l2Norm {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ)
    (J : Finset (Fin M)) (v : Fin n → ℝ) :
    projColSpanNorm X J v ≤ l2Norm v := by
  unfold projColSpanNorm
  rw [← norm_toLp_eq_l2Norm v]
  calc ‖(Submodule.orthogonalProjectionOnto (colSpanSubmodule X J) (WithLp.toLp 2 v) :
          EuclideanSpace ℝ (Fin n))‖
      = ‖Submodule.orthogonalProjectionOnto (colSpanSubmodule X J) (WithLp.toLp 2 v)‖ := rfl
    _ ≤ ‖Submodule.orthogonalProjectionOnto (colSpanSubmodule X J)‖ *
          ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ :=
        mul_le_mul_of_nonneg_right (Submodule.orthogonalProjectionOnto_norm_le _) (norm_nonneg _)
    _ = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := one_mul _

private lemma projColSpanNorm_eq_l2Norm_of_mem {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ)
    (J : Finset (Fin M)) (x : Fin M → ℝ) :
    projColSpanNorm X J (X.mulVec (restrictVec J x)) = l2Norm (X.mulVec (restrictVec J x)) := by
  unfold projColSpanNorm
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, mulVec_restrict_mem_colSpan X J x⟩,
    norm_toLp_eq_l2Norm]

private lemma projColSpanNorm_add_le {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ)
    (J : Finset (Fin M)) (u v : Fin n → ℝ) :
    projColSpanNorm X J (u + v) ≤ projColSpanNorm X J u + projColSpanNorm X J v := by
  unfold projColSpanNorm
  have hadd : WithLp.toLp 2 (u + v) = (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)) + WithLp.toLp 2 v := rfl
  rw [hadd, map_add, Submodule.coe_add]
  exact norm_add_le _ _

private lemma projColSpanNorm_list_sum_le {n M : ℕ} (X : Matrix (Fin n) (Fin M) ℝ)
    (J : Finset (Fin M)) :
    ∀ (vs : List (Fin n → ℝ)),
      projColSpanNorm X J vs.sum ≤ (vs.map (projColSpanNorm X J)).sum := by
  intro vs; induction vs with
  | nil => simp [projColSpanNorm]
  | cons v t ih =>
    simp only [List.sum_cons, List.map_cons]
    have h1 := projColSpanNorm_add_le X J v t.sum
    linarith

private lemma projColSpanNorm_col_block_le_theta {n M s : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin M) ℝ) (hφ : 0 < phiMinK X (2 * s))
    {J₀₁ B : Finset (Fin M)} (hd : Disjoint B J₀₁) (hJ₀₁ : J₀₁.card ≤ 2 * s) (hB : B.card ≤ s)
    (δ : Fin M → ℝ) :
    projColSpanNorm X J₀₁ (X.mulVec (restrictVec B δ)) / Real.sqrt (n : ℝ) ≤
      (thetaCorr X s (2 * s) / Real.sqrt (phiMinK X (2 * s))) * l2Norm (restrictVec B δ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let K := colSpanSubmodule X J₀₁
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X.mulVec (restrictVec B δ))
  let p := Submodule.orthogonalProjectionOnto K v
  have hp_mem : (p : EuclideanSpace ℝ (Fin n)) ∈ K := p.2
  -- Express p as X.mulVec u with support u ⊆ J₀₁
  have hex_u : ∃ u : Fin M → ℝ, support u ⊆ J₀₁ ∧ (p : EuclideanSpace ℝ (Fin n)) = WithLp.toLp 2 (X.mulVec u) := by
    have hspan : (p : EuclideanSpace ℝ (Fin n)) ∈
        Submodule.span ℝ (Set.range fun j : {j // j ∈ J₀₁} => (WithLp.toLp 2 (fun i => X i j.1) : EuclideanSpace ℝ (Fin n))) := by
      have heq : (Set.range fun j : {j // j ∈ J₀₁} => (WithLp.toLp 2 (fun i => X i j.1) : EuclideanSpace ℝ (Fin n))) =
          (fun j : Fin M => WithLp.toLp 2 (fun i : Fin n => X i j)) '' (J₀₁ : Set (Fin M)) := by
        ext z; simp [Set.mem_image, Set.mem_range]
      rw [heq]; exact hp_mem
    rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hspan with ⟨c, hc⟩
    classical
    let u : Fin M → ℝ := fun j => if h : j ∈ J₀₁ then c ⟨j, h⟩ else 0
    refine ⟨u, fun j hj => ?_, ?_⟩
    · simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, u] at hj
      by_contra hnot; simp [hnot] at hj
    · rw [← hc]; ext i
      simp only [Finsupp.sum, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_sum,
        Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_subset (Finset.subset_univ c.support) (fun j _ hj => by simp [Finsupp.notMem_support_iff.mp hj])]
      have h1 : ∑ j ∈ (Finset.univ : Finset {j // j ∈ J₀₁}), c j * X i j.1 =
          ∑ j ∈ J₀₁, u j * X i j := by
        rw [← Finset.sum_attach J₀₁ (fun j => u j * X i j)]
        refine Finset.sum_congr rfl fun j _ => by simp [u, j.2]
      have h2 : ∑ j : Fin M, X i j * u j = ∑ j ∈ J₀₁, u j * X i j := by
        have : ∑ j : Fin M, X i j * u j = ∑ j : Fin M, if j ∈ J₀₁ then u j * X i j else 0 :=
          Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ J₀₁ <;> simp [u, hj, mul_comm]
        rw [this, ← Finset.sum_filter]; congr 1; ext j; simp
      rw [h1, h2]
  rcases hex_u with ⟨u, hu_supp, hp_eq⟩
  by_cases hp0 : ‖(p : EuclideanSpace ℝ (Fin n))‖ = 0
  · change ‖(p : EuclideanSpace ℝ (Fin n))‖ / Real.sqrt (n : ℝ) ≤ _
    rw [hp0, zero_div]
    exact mul_nonneg (div_nonneg (thetaCorr_nonneg hn X) (Real.sqrt_nonneg _)) (l2Norm_nonneg _)
  · have hp_pos : 0 < ‖(p : EuclideanSpace ℝ (Fin n))‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp0)
    have hu_ne : u ≠ 0 := by
      intro h0; subst h0; rw [Matrix.mulVec_zero] at hp_eq
      have : (p : EuclideanSpace ℝ (Fin n)) = 0 := by rw [hp_eq]; rfl
      exact hp0 (by rw [this, norm_zero])
    -- ‖p‖² = ⟨p, v⟩ = dotProduct (X.mulVec u) (X.mulVec (restrictVec B δ))
    have hinner : ‖(p : EuclideanSpace ℝ (Fin n))‖ ^ 2 = dotProduct (X.mulVec (restrictVec B δ)) (X.mulVec u) := by
      have heq : @inner ℝ _ _ v (p : EuclideanSpace ℝ (Fin n)) = ‖(p : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
        have h1 := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right p v
        have h2 : @inner ℝ _ _ p p = ‖p‖ ^ 2 := real_inner_self_eq_norm_sq p
        change @inner ℝ _ _ p p = @inner ℝ _ _ v (p : EuclideanSpace ℝ (Fin n)) at h1
        rw [← h1, h2]; rfl
      rw [← heq, hp_eq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [v, dotProduct_comm]
    have hsp_u : sparsity u ≤ 2 * s := (Finset.card_le_card hu_supp).trans hJ₀₁
    have hsp_B : support (restrictVec B δ) ⊆ B := fun j hj => by
      simp only [support, restrictVec, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hnot; simp [hnot] at hj
    have hphi : phiMinK X (2 * s) * l2NormSq u ≤ l2NormSq (X.mulVec u) / (n : ℝ) :=
      phiMinK_mul_le X hu_ne hsp_u
    have hp_norm_eq : ‖(p : EuclideanSpace ℝ (Fin n))‖ = l2Norm (X.mulVec u) := by
      rw [hp_eq, norm_toLp_eq_l2Norm]
    have hlow : Real.sqrt (phiMinK X (2 * s)) * l2Norm u ≤ ‖(p : EuclideanSpace ℝ (Fin n))‖ / Real.sqrt (n : ℝ) := by
      rw [hp_norm_eq, ← empNorm_eq_l2Norm_div_sqrt]
      unfold empNorm l2Norm; rw [← Real.sqrt_mul (le_of_lt hφ)]
      exact Real.sqrt_le_sqrt hphi
    have hdot_le : dotProduct (X.mulVec (restrictVec B δ)) (X.mulVec u) ≤
        thetaCorr X s (2 * s) * ((n : ℝ) * l2Norm (restrictVec B δ) * l2Norm u) :=
      (le_abs_self _).trans (abs_dot_le_thetaCorr hn X hd hB hJ₀₁ hsp_B hu_supp)
    have hsq_le : (‖(p : EuclideanSpace ℝ (Fin n))‖ / Real.sqrt (n : ℝ)) ^ 2 ≤
        thetaCorr X s (2 * s) * l2Norm (restrictVec B δ) * l2Norm u := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hn0), hinner, div_le_iff₀ hn0]
      linarith
    have hφsq : 0 < Real.sqrt (phiMinK X (2 * s)) := Real.sqrt_pos.mpr hφ
    have hcomb : (‖(p : EuclideanSpace ℝ (Fin n))‖ / Real.sqrt (n : ℝ)) ^ 2 * Real.sqrt (phiMinK X (2 * s)) ≤
        thetaCorr X s (2 * s) * l2Norm (restrictVec B δ) * (‖(p : EuclideanSpace ℝ (Fin n))‖ / Real.sqrt (n : ℝ)) := by
      have h1 : thetaCorr X s (2 * s) * l2Norm (restrictVec B δ) * (Real.sqrt (phiMinK X (2 * s)) * l2Norm u) ≤
          thetaCorr X s (2 * s) * l2Norm (restrictVec B δ) * (‖(p : EuclideanSpace ℝ (Fin n))‖ / Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlow (mul_nonneg (thetaCorr_nonneg hn X) (l2Norm_nonneg _))
      nlinarith
    have hdiv_pos : 0 < ‖(p : EuclideanSpace ℝ (Fin n))‖ / Real.sqrt (n : ℝ) :=
      div_pos hp_pos (Real.sqrt_pos.mpr hn0)
    change ‖(p : EuclideanSpace ℝ (Fin n))‖ / Real.sqrt (n : ℝ) ≤ _
    rw [div_mul_eq_mul_div, le_div_iff₀ hφsq]
    nlinarith

-- Proof of claim_1 (Lemma 4.1)
theorem prove_claim_1 : claim_1 := by
  intro n M s c₀ X hn hs h2s hc₀
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  have hM1 : 1 ≤ M := by omega
  -- Shared block-decomposition step: given any m ≥ s with s+m ≤ M and per-block factor α ≥ 0,
  -- |P_{01} X δ|_2 / √n ≥ (√(phiMinK (s+m)) - α * c₀ * √(s/m)) * |δ_{J_{01}}|_2
  have hcore : ∀ (m : ℕ) (α : ℝ), s ≤ m → s + m ≤ M → 0 ≤ α →
      0 ≤ phiMinK X (s + m) →
      (∀ (J₀₁ B : Finset (Fin M)) (δ : Fin M → ℝ),
        Disjoint B J₀₁ → J₀₁.card ≤ s + m → B.card ≤ m →
        projColSpanNorm X J₀₁ (X.mulVec (restrictVec B δ)) / Real.sqrt (n : ℝ) ≤
          α * l2Norm (restrictVec B δ)) →
      ∀ (J₀ J₁ : Finset (Fin M)) (δ : Fin M → ℝ),
        J₀.card ≤ s → IsTopOutside J₀ J₁ m δ →
        l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ) →
        (Real.sqrt (phiMinK X (s + m)) - α * c₀ * Real.sqrt ((s : ℝ) / (m : ℝ))) *
            l2Norm (restrictVec (J₀ ∪ J₁) δ) ≤
          projColSpanNorm X (J₀ ∪ J₁) (X.mulVec δ) / Real.sqrt (n : ℝ) := by
    intro m α hsm hsmM hα0 hφ0 hblk J₀ J₁ δ hJ₀ htop hcone
    have hm1 : 1 ≤ m := by omega
    have hJ₁c : J₁.card = m := by rw [htop.2.1]; exact min_eq_left (by omega)
    let J₀₁ := J₀ ∪ J₁
    have hJ₀₁c : J₀₁.card ≤ s + m := (Finset.card_union_le J₀ J₁).trans (by omega)
    let R := J₀₁ᶜ
    have hord : ∀ a ∈ J₁, ∀ b ∈ R, |δ b| ≤ |δ a| := fun a ha b hb =>
      htop.2.2 a ha b (Finset.mem_compl.mp hb)
    rcases exists_tail_blocks hm1 δ R.card R le_rfl J₁ hJ₁c hord with ⟨L, hLmem, hLdisj, hLcov, hLsum⟩
    have hsplit_l1 : l1Norm (restrictVec J₁ δ) + l1Norm (restrictVec R δ) = l1Norm (restrictVec J₀ᶜ δ) := by
      rw [l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum]
      have hd : Disjoint J₁ R := Finset.disjoint_left.mpr fun x hx1 hxR =>
        (Finset.mem_compl.mp hxR) (Finset.mem_union_right _ hx1)
      rw [← Finset.sum_union hd]; congr 1; ext x
      simp only [R, J₀₁, Finset.mem_union, Finset.mem_compl]
      constructor
      · rintro (hx1 | hxR)
        · exact fun hx0 => Finset.disjoint_left.mp htop.1 hx0 hx1
        · exact fun hx0 => hxR (Or.inl hx0)
      · intro hx0; by_cases hx1 : x ∈ J₁
        · exact Or.inl hx1
        · exact Or.inr (fun h => h.elim hx0 hx1)
    rw [hsplit_l1] at hLsum
    -- Decompose X δ = X δ_{J₀₁} + ∑_{B ∈ L} X δ_B
    have hvec_decomp : X.mulVec δ =
        X.mulVec (restrictVec J₀₁ δ) + (L.map fun B => X.mulVec (restrictVec B δ)).sum := by
      have hfold : L.foldr (· ∪ ·) ∅ = R := by
        ext x; constructor
        · intro hx
          have hex : ∃ B ∈ L, x ∈ B := by
            clear hLmem hLdisj hLcov hLsum
            induction L with
            | nil => simp at hx
            | cons C u ihu =>
              simp only [List.foldr_cons, Finset.mem_union] at hx
              rcases hx with hxC | hxu
              · exact ⟨C, List.mem_cons_self, hxC⟩
              · rcases ihu hxu with ⟨B', hB', hxB'⟩; exact ⟨B', List.mem_cons_of_mem _ hB', hxB'⟩
          rcases hex with ⟨B, hB, hxB⟩; exact (hLmem B hB).1 hxB
        · intro hxR; rcases hLcov x hxR with ⟨B, hB, hxB⟩
          clear hLmem hLdisj hLcov hLsum
          induction L with
          | nil => simp at hB
          | cons C u ihu =>
            simp only [List.foldr_cons, Finset.mem_union]
            rcases List.mem_cons.mp hB with rfl | hBu
            · exact Or.inl hxB
            · exact Or.inr (ihu hBu)
      have hsum_vec : ∀ (L' : List (Finset (Fin M))), L'.Pairwise Disjoint →
          (L'.map fun B => restrictVec B δ).sum = restrictVec (L'.foldr (· ∪ ·) ∅) δ := by
        intro L'; induction L' with
        | nil => intro _; ext j; simp [restrictVec]
        | cons B t ih =>
          intro hp; rcases List.pairwise_cons.mp hp with ⟨hBt, htp⟩
          simp only [List.map_cons, List.sum_cons, List.foldr_cons]
          rw [ih htp]; ext j
          simp only [Pi.add_apply, restrictVec, Finset.mem_union]
          by_cases hjB : j ∈ B
          · have hjnot : j ∉ t.foldr (· ∪ ·) ∅ := by
              intro hmem
              have hex : ∃ B' ∈ t, j ∈ B' := by
                have hmem_fold : ∀ (L' : List (Finset (Fin M))), j ∈ L'.foldr (· ∪ ·) ∅ → ∃ B' ∈ L', j ∈ B' := by
                  intro L'; induction L' with
                  | nil => intro h; simp at h
                  | cons C u ihu =>
                    intro h; simp only [List.foldr_cons, Finset.mem_union] at h
                    rcases h with hjC | hju
                    · exact ⟨C, List.mem_cons_self, hjC⟩
                    · rcases ihu hju with ⟨B', hB', hjB'⟩; exact ⟨B', List.mem_cons_of_mem _ hB', hjB'⟩
                exact hmem_fold t hmem
              rcases hex with ⟨B', hB', hjB'⟩
              exact Finset.disjoint_left.mp (hBt B' hB') hjB hjB'
            simp [hjB, hjnot]
          · by_cases hjt : j ∈ t.foldr (· ∪ ·) ∅ <;> simp [hjB, hjt]
      have hδ_sum : δ = restrictVec J₀₁ δ + (L.map fun B => restrictVec B δ).sum := by
        rw [hsum_vec L hLdisj, hfold]; ext j; simp only [Pi.add_apply, restrictVec, R, Finset.mem_compl]
        by_cases hj : j ∈ J₀₁ <;> simp [hj]
      have hmul_list : ∀ (vs : List (Fin M → ℝ)), X.mulVec vs.sum = (vs.map X.mulVec).sum := by
        intro vs; induction vs with
        | nil => simp [Matrix.mulVec_zero]
        | cons v t ih => simp only [List.sum_cons, List.map_cons, Matrix.mulVec_add, ih]
      conv_lhs => rw [hδ_sum]
      rw [Matrix.mulVec_add, hmul_list, List.map_map]; rfl
    -- Reverse triangle inequality on P_{01}
    have htri : projColSpanNorm X J₀₁ (X.mulVec (restrictVec J₀₁ δ)) -
          projColSpanNorm X J₀₁ ((L.map fun B => X.mulVec (restrictVec B δ)).sum) ≤
        projColSpanNorm X J₀₁ (X.mulVec δ) := by
      have heq : X.mulVec (restrictVec J₀₁ δ) =
          X.mulVec δ + -((L.map fun B => X.mulVec (restrictVec B δ)).sum) := by
        rw [hvec_decomp]; ext i; simp
      have h1 := projColSpanNorm_add_le X J₀₁ (X.mulVec δ) (-((L.map fun B => X.mulVec (restrictVec B δ)).sum))
      rw [← heq] at h1
      have hneg : projColSpanNorm X J₀₁ (-((L.map fun B => X.mulVec (restrictVec B δ)).sum)) =
          projColSpanNorm X J₀₁ ((L.map fun B => X.mulVec (restrictVec B δ)).sum) := by
        unfold projColSpanNorm
        have : (WithLp.toLp 2 (-((L.map fun B => X.mulVec (restrictVec B δ)).sum)) : EuclideanSpace ℝ (Fin n)) =
            -(WithLp.toLp 2 ((L.map fun B => X.mulVec (restrictVec B δ)).sum)) := rfl
        rw [this, map_neg, Submodule.coe_neg, norm_neg]
      linarith
    -- Lower bound on first term: |P_{01} X δ_{J₀₁}|_2 / √n ≥ √(phiMinK (s+m)) * |δ_{J₀₁}|_2
    have hfirst : Real.sqrt (phiMinK X (s + m)) * l2Norm (restrictVec J₀₁ δ) ≤
        projColSpanNorm X J₀₁ (X.mulVec (restrictVec J₀₁ δ)) / Real.sqrt (n : ℝ) := by
      rw [projColSpanNorm_eq_l2Norm_of_mem, ← empNorm_eq_l2Norm_div_sqrt]
      by_cases h0 : restrictVec J₀₁ δ = 0
      · rw [h0]; simp [l2Norm, l2NormSq, empNorm, empNormSq]
      · have hsp : sparsity (restrictVec J₀₁ δ) ≤ s + m := by
          have hsub : support (restrictVec J₀₁ δ) ⊆ J₀₁ := fun j hj => by
            simp only [support, restrictVec, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            by_contra hnot; simp [hnot] at hj
          exact (Finset.card_le_card hsub).trans hJ₀₁c
        have hq := phiMinK_mul_le X h0 hsp
        unfold empNorm l2Norm; rw [← Real.sqrt_mul hφ0]
        exact Real.sqrt_le_sqrt hq
    -- Upper bound on tail sum
    have htail : projColSpanNorm X J₀₁ ((L.map fun B => X.mulVec (restrictVec B δ)).sum) / Real.sqrt (n : ℝ) ≤
        α * c₀ * Real.sqrt ((s : ℝ) / (m : ℝ)) * l2Norm (restrictVec J₀₁ δ) := by
      have h1 := projColSpanNorm_list_sum_le X J₀₁ (L.map fun B => X.mulVec (restrictVec B δ))
      have h2 : ((L.map fun B => X.mulVec (restrictVec B δ)).map (projColSpanNorm X J₀₁)).sum / Real.sqrt (n : ℝ) ≤
          α * (L.map fun B => l2Norm (restrictVec B δ)).sum := by
        rw [List.map_map]
        have hsum_le : ∀ (L' : List (Finset (Fin M))), (∀ B ∈ L', B ⊆ R ∧ B.card ≤ m) →
            (L'.map fun B => projColSpanNorm X J₀₁ (X.mulVec (restrictVec B δ))).sum / Real.sqrt (n : ℝ) ≤
              α * (L'.map fun B => l2Norm (restrictVec B δ)).sum := by
          intro L'; induction L' with
          | nil => intro _; simp
          | cons B t ih =>
            intro hmem
            have hB := hmem B List.mem_cons_self
            have hdB : Disjoint B J₀₁ := Finset.disjoint_left.mpr fun x hxB hx01 =>
              (Finset.mem_compl.mp (hB.1 hxB)) hx01
            have hB_le := hblk J₀₁ B δ hdB hJ₀₁c hB.2
            have iht := ih fun C hC => hmem C (List.mem_cons_of_mem _ hC)
            simp only [List.map_cons, List.sum_cons, add_div, mul_add]
            linarith
        exact hsum_le L hLmem
      have h3 : (L.map fun B => l2Norm (restrictVec B δ)).sum ≤
          c₀ * Real.sqrt ((s : ℝ) / (m : ℝ)) * l2Norm (restrictVec J₀₁ δ) := by
        have hc1 : l1Norm (restrictVec J₀ δ) ≤ Real.sqrt (s : ℝ) * l2Norm (restrictVec J₀ δ) :=
          (l1Norm_restrict_le_sqrt_card_mul_l2 J₀ δ).trans
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hJ₀)) (l2Norm_nonneg _))
        have hc2 : l2Norm (restrictVec J₀ δ) ≤ l2Norm (restrictVec J₀₁ δ) :=
          l2Norm_restrict_mono Finset.subset_union_left δ
        have hc3 : l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * Real.sqrt (s : ℝ) * l2Norm (restrictVec J₀₁ δ) := by
          have : c₀ * l1Norm (restrictVec J₀ δ) ≤ c₀ * (Real.sqrt (s : ℝ) * l2Norm (restrictVec J₀₁ δ)) :=
            mul_le_mul_of_nonneg_left (hc1.trans (mul_le_mul_of_nonneg_left hc2 (Real.sqrt_nonneg _))) (le_of_lt hc₀)
          linarith
        calc (L.map fun B => l2Norm (restrictVec B δ)).sum
            ≤ l1Norm (restrictVec J₀ᶜ δ) / Real.sqrt (m : ℝ) := hLsum
          _ ≤ (c₀ * Real.sqrt (s : ℝ) * l2Norm (restrictVec J₀₁ δ)) / Real.sqrt (m : ℝ) :=
              div_le_div_of_nonneg_right hc3 (Real.sqrt_nonneg _)
          _ = c₀ * (Real.sqrt (s : ℝ) / Real.sqrt (m : ℝ)) * l2Norm (restrictVec J₀₁ δ) := by ring
          _ = c₀ * Real.sqrt ((s : ℝ) / (m : ℝ)) * l2Norm (restrictVec J₀₁ δ) := by
              rw [Real.sqrt_div (Nat.cast_nonneg s)]
      have h1' : projColSpanNorm X J₀₁ ((L.map fun B => X.mulVec (restrictVec B δ)).sum) / Real.sqrt (n : ℝ) ≤
          ((L.map fun B => X.mulVec (restrictVec B δ)).map (projColSpanNorm X J₀₁)).sum / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hnsq)
      have h23 : α * (L.map fun B => l2Norm (restrictVec B δ)).sum ≤
          α * (c₀ * Real.sqrt ((s : ℝ) / (m : ℝ)) * l2Norm (restrictVec J₀₁ δ)) :=
        mul_le_mul_of_nonneg_left h3 hα0
      linarith
    have htri' := div_le_div_of_nonneg_right htri (le_of_lt hnsq)
    rw [sub_div] at htri'
    linarith
  constructor
  · -- Part (i): Assumption 1
    intro hA1
    have hθ0 : 0 ≤ thetaCorr X s (2 * s) := thetaCorr_nonneg hn X
    have hφ_pos : 0 < phiMinK X (2 * s) := by nlinarith
    have hκ1_pos : 0 < kappa1 X s c₀ := by
      unfold kappa1
      have h1 : 0 < Real.sqrt (phiMinK X (2 * s)) := Real.sqrt_pos.mpr hφ_pos
      have h2 : c₀ * thetaCorr X s (2 * s) / phiMinK X (2 * s) < 1 := (div_lt_one hφ_pos).mpr hA1
      nlinarith
    have hproj : ∀ (J₀ J₁ : Finset (Fin M)) (δ : Fin M → ℝ),
        J₀.card ≤ s → IsTopOutside J₀ J₁ s δ →
        l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ) →
        kappa1 X s c₀ * l2Norm (restrictVec (J₀ ∪ J₁) δ) ≤
          projColSpanNorm X (J₀ ∪ J₁) (X.mulVec δ) / Real.sqrt (n : ℝ) := by
      intro J₀ J₁ δ hJ₀ htop hcone
      have h := hcore s (thetaCorr X s (2 * s) / Real.sqrt (phiMinK X (2 * s))) le_rfl (by omega)
        (div_nonneg hθ0 (Real.sqrt_nonneg _)) (by rw [show s + s = 2 * s by omega]; exact le_of_lt hφ_pos)
        (fun J₀₁ B δ' hd hJ₀₁ hB => by
          rw [show s + s = 2 * s by omega] at hJ₀₁
          exact projColSpanNorm_col_block_le_theta hn X hφ_pos hd hJ₀₁ hB δ')
        J₀ J₁ δ hJ₀ htop hcone
      have hcoef : kappa1 X s c₀ =
          Real.sqrt (phiMinK X (s + s)) -
            thetaCorr X s (2 * s) / Real.sqrt (phiMinK X (2 * s)) * c₀ * Real.sqrt ((s : ℝ) / (s : ℝ)) := by
        unfold kappa1
        have hsne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
        rw [show s + s = 2 * s by omega, div_self hsne, Real.sqrt_one, mul_one]
        have hsq : Real.sqrt (phiMinK X (2 * s)) * Real.sqrt (phiMinK X (2 * s)) = phiMinK X (2 * s) :=
          Real.mul_self_sqrt (le_of_lt hφ_pos)
        have hsqne : Real.sqrt (phiMinK X (2 * s)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hφ_pos)
        field_simp; nlinarith
      rw [hcoef]; exact h
    have hκ1_le : kappa1 X s c₀ ≤ kappaREm X s s c₀ := by
      unfold kappaREm
      have hne : { t : ℝ | ∃ (J₀ J₁ : Finset (Fin M)) (δ : Fin M → ℝ),
          J₀.card ≤ s ∧ IsTopOutside J₀ J₁ s δ ∧ δ ≠ 0 ∧
          l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ) ∧
          t = empNorm (X.mulVec δ) / l2Norm (restrictVec (J₀ ∪ J₁) δ) }.Nonempty := by
        rcases kappaRE_nonempty (s := (s : ℝ)) X hM1 (by exact_mod_cast hs) (le_of_lt hc₀) with ⟨_, J₀, δ, hJ₀, hδ, hcone, _⟩
        rcases exists_topOutside J₀ s δ with ⟨J₁, htop⟩
        exact ⟨_, J₀, J₁, δ, by exact_mod_cast hJ₀, htop, hδ, hcone, rfl⟩
      refine le_csInf hne ?_
      rintro _ ⟨J₀, J₁, δ, hJ₀, htop, hδ, hcone, rfl⟩
      have hpos : 0 < l2Norm (restrictVec (J₀ ∪ J₁) δ) :=
        lt_of_lt_of_le (l2Norm_pos_of_ne_zero (restrictVec_ne_zero_of_cone hδ hcone))
          (l2Norm_restrict_mono Finset.subset_union_left δ)
      rw [le_div_iff₀ hpos]
      have hp1 := hproj J₀ J₁ δ hJ₀ htop hcone
      have hp2 : projColSpanNorm X (J₀ ∪ J₁) (X.mulVec δ) / Real.sqrt (n : ℝ) ≤ empNorm (X.mulVec δ) := by
        rw [empNorm_eq_l2Norm_div_sqrt]
        exact div_le_div_of_nonneg_right (projColSpanNorm_le_l2Norm X (J₀ ∪ J₁) (X.mulVec δ)) (le_of_lt hnsq)
      exact hp1.trans hp2
    exact ⟨hκ1_pos, hκ1_le, kappaREm_le_kappaRE X hM1 hs (le_of_lt hc₀), hproj⟩
  · -- Part (ii): Assumption 2
    intro m hsm hsmM hA2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hφmax0 : 0 ≤ phiMaxK X m := phiMaxK_nonneg X
    have hφ_pos : 0 < phiMinK X (s + m) := by
      have hnn : 0 ≤ c₀ ^ 2 * (s : ℝ) * phiMaxK X m := by positivity
      nlinarith
    have hκ2_pos : 0 < kappa2 X s m c₀ := by
      unfold kappa2
      have h1 : 0 < Real.sqrt (phiMinK X (s + m)) := Real.sqrt_pos.mpr hφ_pos
      have hsq_lt : (c₀ * Real.sqrt ((s : ℝ) * phiMaxK X m / ((m : ℝ) * phiMinK X (s + m)))) ^ 2 < 1 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [mul_div_assoc', div_lt_one (by positivity)]; nlinarith
      have hlt : c₀ * Real.sqrt ((s : ℝ) * phiMaxK X m / ((m : ℝ) * phiMinK X (s + m))) < 1 := by
        nlinarith [mul_nonneg (le_of_lt hc₀) (Real.sqrt_nonneg ((s : ℝ) * phiMaxK X m / ((m : ℝ) * phiMinK X (s + m))))]
      nlinarith
    have hproj : ∀ (J₀ J₁ : Finset (Fin M)) (δ : Fin M → ℝ),
        J₀.card ≤ s → IsTopOutside J₀ J₁ m δ →
        l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ) →
        kappa2 X s m c₀ * l2Norm (restrictVec (J₀ ∪ J₁) δ) ≤
          projColSpanNorm X (J₀ ∪ J₁) (X.mulVec δ) / Real.sqrt (n : ℝ) := by
      intro J₀ J₁ δ hJ₀ htop hcone
      have h := hcore m (Real.sqrt (phiMaxK X m)) hsm hsmM (Real.sqrt_nonneg _) (le_of_lt hφ_pos)
        (fun J₀₁ B δ' _ _ hB => by
          have h1 : projColSpanNorm X J₀₁ (X.mulVec (restrictVec B δ')) / Real.sqrt (n : ℝ) ≤
              empNorm (X.mulVec (restrictVec B δ')) := by
            rw [empNorm_eq_l2Norm_div_sqrt]
            exact div_le_div_of_nonneg_right (projColSpanNorm_le_l2Norm X J₀₁ _) (le_of_lt hnsq)
          have hsp : sparsity (restrictVec B δ') ≤ m := by
            have hsub : support (restrictVec B δ') ⊆ B := fun j hj => by
              simp only [support, restrictVec, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              by_contra hnot; simp [hnot] at hj
            exact (Finset.card_le_card hsub).trans hB
          have h2 : empNorm (X.mulVec (restrictVec B δ')) ≤ Real.sqrt (phiMaxK X m) * l2Norm (restrictVec B δ') := by
            unfold empNorm l2Norm; rw [← Real.sqrt_mul hφmax0]
            exact Real.sqrt_le_sqrt (quadForm_le_phiMaxK_mul X hsp)
          exact h1.trans h2)
        J₀ J₁ δ hJ₀ htop hcone
      have hcoef : kappa2 X s m c₀ =
          Real.sqrt (phiMinK X (s + m)) -
            Real.sqrt (phiMaxK X m) * c₀ * Real.sqrt ((s : ℝ) / (m : ℝ)) := by
        unfold kappa2
        rw [mul_sub, mul_one]
        congr 1
        have hmul : Real.sqrt (phiMinK X (s + m)) *
              Real.sqrt ((s : ℝ) * phiMaxK X m / ((m : ℝ) * phiMinK X (s + m))) =
            Real.sqrt (phiMaxK X m) * Real.sqrt ((s : ℝ) / (m : ℝ)) := by
          rw [← Real.sqrt_mul (le_of_lt hφ_pos), ← Real.sqrt_mul hφmax0]
          congr 1; have hne := ne_of_gt hφ_pos; field_simp
        calc Real.sqrt (phiMinK X (s + m)) * (c₀ * Real.sqrt ((s : ℝ) * phiMaxK X m / ((m : ℝ) * phiMinK X (s + m))))
            = c₀ * (Real.sqrt (phiMinK X (s + m)) * Real.sqrt ((s : ℝ) * phiMaxK X m / ((m : ℝ) * phiMinK X (s + m)))) := by ring
          _ = c₀ * (Real.sqrt (phiMaxK X m) * Real.sqrt ((s : ℝ) / (m : ℝ))) := by rw [hmul]
          _ = Real.sqrt (phiMaxK X m) * c₀ * Real.sqrt ((s : ℝ) / (m : ℝ)) := by ring
      rw [hcoef]; exact h
    have hκ2_le : kappa2 X s m c₀ ≤ kappaREm X s m c₀ := by
      unfold kappaREm
      have hne : { t : ℝ | ∃ (J₀ J₁ : Finset (Fin M)) (δ : Fin M → ℝ),
          J₀.card ≤ s ∧ IsTopOutside J₀ J₁ m δ ∧ δ ≠ 0 ∧
          l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ) ∧
          t = empNorm (X.mulVec δ) / l2Norm (restrictVec (J₀ ∪ J₁) δ) }.Nonempty := by
        rcases kappaRE_nonempty (s := (s : ℝ)) X hM1 (by exact_mod_cast hs) (le_of_lt hc₀) with ⟨_, J₀, δ, hJ₀, hδ, hcone, _⟩
        rcases exists_topOutside J₀ m δ with ⟨J₁, htop⟩
        exact ⟨_, J₀, J₁, δ, by exact_mod_cast hJ₀, htop, hδ, hcone, rfl⟩
      refine le_csInf hne ?_
      rintro _ ⟨J₀, J₁, δ, hJ₀, htop, hδ, hcone, rfl⟩
      have hpos : 0 < l2Norm (restrictVec (J₀ ∪ J₁) δ) :=
        lt_of_lt_of_le (l2Norm_pos_of_ne_zero (restrictVec_ne_zero_of_cone hδ hcone))
          (l2Norm_restrict_mono Finset.subset_union_left δ)
      rw [le_div_iff₀ hpos]
      have hp1 := hproj J₀ J₁ δ hJ₀ htop hcone
      have hp2 : projColSpanNorm X (J₀ ∪ J₁) (X.mulVec δ) / Real.sqrt (n : ℝ) ≤ empNorm (X.mulVec δ) := by
        rw [empNorm_eq_l2Norm_div_sqrt]
        exact div_le_div_of_nonneg_right (projColSpanNorm_le_l2Norm X (J₀ ∪ J₁) (X.mulVec δ)) (le_of_lt hnsq)
      exact hp1.trans hp2
    exact ⟨hκ2_pos, hκ2_le, kappaREm_le_kappaRE X hM1 hs (le_of_lt hc₀), hproj⟩

-- Deterministic core of Lemma B.1 on event A
private lemma lemma_B1_det {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (X : Matrix (Fin n) (Fin M) ℝ) (f w : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (hcol : ∀ j : Fin M, 0 < colNorm X j)
    {βL : Fin M → ℝ} (hL : IsLassoSol X (f + w) r βL)
    (hA : ∀ j : Fin M, |dotProduct (fun i => X i j) w / (n : ℝ)| ≤ (1 / 2) * r * colNorm X j) :
    (∀ β : Fin M → ℝ,
      empNormSq (X.mulVec βL - f) + r * ∑ j : Fin M, colNorm X j * |βL j - β j| ≤
        empNormSq (X.mulVec β - f) + 4 * r * ∑ j ∈ support β, colNorm X j * |βL j - β j| ∧
      empNormSq (X.mulVec β - f) + 4 * r * ∑ j ∈ support β, colNorm X j * |βL j - β j| ≤
        empNormSq (X.mulVec β - f) +
          4 * r * Real.sqrt (sparsity β : ℝ) *
            Real.sqrt (∑ j ∈ support β, (colNorm X j) ^ 2 * |βL j - β j| ^ 2)) ∧
    linfNorm (fun j => dotProduct (fun i => X i j) (f - X.mulVec βL) / (n : ℝ)) ≤ 3 * r * fMax X / 2 ∧
    (sparsity βL : ℝ) ≤ 4 * phiMax X / (fMin X) ^ 2 * (empNormSq (X.mulVec βL - f) / r ^ 2) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfm : 0 < fMin X := fMin_pos_of_colNorm_pos hM X hcol
  have hfm_le : fMin X ≤ fMax X := fMin_le_fMax hM X
  refine ⟨fun β => ⟨?_, ?_⟩, ?_, ?_⟩
  · -- (B.1) part 1
    have hopt := hL β
    unfold lassoObj at hopt
    have hexpL : empNormSq ((f + w) - X.mulVec βL) =
        empNormSq (X.mulVec βL - f) - 2 * dotProduct (X.mulVec βL - f) w / (n : ℝ) + empNormSq w := by
      have : (f + w) - X.mulVec βL = w - (X.mulVec βL - f) := by ext i; simp; ring
      rw [this, empNormSq_sub_expand, dotProduct_comm]; ring
    have hexpβ : empNormSq ((f + w) - X.mulVec β) =
        empNormSq (X.mulVec β - f) - 2 * dotProduct (X.mulVec β - f) w / (n : ℝ) + empNormSq w := by
      have : (f + w) - X.mulVec β = w - (X.mulVec β - f) := by ext i; simp; ring
      rw [this, empNormSq_sub_expand, dotProduct_comm]; ring
    rw [hexpL, hexpβ] at hopt
    have hdot_diff : 2 * dotProduct (X.mulVec βL - f) w / (n : ℝ) - 2 * dotProduct (X.mulVec β - f) w / (n : ℝ) =
        2 * (dotProduct (X.mulVec (βL - β)) w / (n : ℝ)) := by
      have h1 : X.mulVec βL - f - (X.mulVec β - f) = X.mulVec (βL - β) := by
        rw [Matrix.mulVec_sub]; ext i; simp
      rw [← sub_div, ← mul_sub, ← sub_dotProduct, h1, mul_div_assoc]
    have hnoise : 2 * (dotProduct (X.mulVec (βL - β)) w / (n : ℝ)) ≤
        r * ∑ j : Fin M, colNorm X j * |βL j - β j| := by
      rw [dotProduct_mulVec_comm, Finset.sum_div]
      calc 2 * ∑ j : Fin M, (βL - β) j * dotProduct (fun i => X i j) w / (n : ℝ)
          ≤ 2 * ∑ j : Fin M, |(βL - β) j * (dotProduct (fun i => X i j) w / (n : ℝ))| := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
            rw [mul_div_assoc]; exact le_abs_self _
        _ = 2 * ∑ j : Fin M, |βL j - β j| * |dotProduct (fun i => X i j) w / (n : ℝ)| := by
            congr 1; refine Finset.sum_congr rfl fun j _ => by rw [abs_mul]; rfl
        _ ≤ 2 * ∑ j : Fin M, |βL j - β j| * ((1 / 2) * r * colNorm X j) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hA j) (abs_nonneg _)) (by norm_num)
        _ = r * ∑ j : Fin M, colNorm X j * |βL j - β j| := by
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have htri_sum : ∑ j : Fin M, colNorm X j * (|βL j - β j| + |β j| - |βL j|) ≤
        2 * ∑ j ∈ support β, colNorm X j * |βL j - β j| := by
      have hterm : ∀ j : Fin M,
          colNorm X j * (|βL j - β j| + |β j| - |βL j|) ≤
            if j ∈ support β then 2 * (colNorm X j * |βL j - β j|) else 0 := fun j => by
        by_cases hj : j ∈ support β
        · rw [if_pos hj]
          have h1 : |β j| - |βL j| ≤ |βL j - β j| := by
            have := abs_sub_abs_le_abs_sub (β j) (βL j)
            rw [abs_sub_comm] at this; linarith
          have hc : 0 ≤ colNorm X j := empNorm_nonneg (fun i => X i j)
          nlinarith
        · rw [if_neg hj]
          have h0 : β j = 0 := by
            simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; exact hj
          rw [h0, sub_zero, abs_zero]; linarith
      calc _ ≤ ∑ j : Fin M, (if j ∈ support β then 2 * (colNorm X j * |βL j - β j|) else 0) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = ∑ j ∈ support β, 2 * (colNorm X j * |βL j - β j|) := by
            rw [← Finset.sum_filter]; congr 1; ext j; simp
        _ = 2 * ∑ j ∈ support β, colNorm X j * |βL j - β j| := (Finset.mul_sum _ _ _).symm
    have hcomb : empNormSq (X.mulVec βL - f) + r * ∑ j : Fin M, colNorm X j * |βL j - β j| ≤
        empNormSq (X.mulVec β - f) + 2 * r * ∑ j : Fin M, colNorm X j * (|βL j - β j| + |β j| - |βL j|) := by
      have hre : 2 * r * ∑ j : Fin M, colNorm X j * (|βL j - β j| + |β j| - |βL j|) =
          2 * r * (∑ j, colNorm X j * |βL j - β j|) + 2 * r * (∑ j, colNorm X j * |β j|) -
          2 * r * (∑ j, colNorm X j * |βL j|) := by
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      linarith
    nlinarith
  · -- (B.1) part 2 (Cauchy-Schwarz)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (support β) (fun _ => (1 : ℝ))
      (fun j => colNorm X j * |βL j - β j|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_pow] at hcs
    have hle : ∑ j ∈ support β, colNorm X j * |βL j - β j| ≤
        Real.sqrt (sparsity β : ℝ) * Real.sqrt (∑ j ∈ support β, (colNorm X j) ^ 2 * |βL j - β j| ^ 2) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs
    nlinarith
  · -- (B.2)
    have hfM0 : 0 ≤ fMax X := le_trans (empNorm_nonneg _) (colNorm_le_fMax X ⟨0, by omega⟩)
    rw [linfNorm_le_iff (by positivity)]
    intro j
    have hk := (lasso_kkt hn X (f + w) (le_of_lt hr) βL hL j).2
    have hsplit : dotProduct (fun i => X i j) (f - X.mulVec βL) / (n : ℝ) =
        dotProduct (fun i => X i j) ((f + w) - X.mulVec βL) / (n : ℝ) -
        dotProduct (fun i => X i j) w / (n : ℝ) := by
      have hsub : f - X.mulVec βL = ((f + w) - X.mulVec βL) - w := by ext i; simp; ring
      rw [hsub, dotProduct_sub, sub_div]
    rw [hsplit]
    calc |dotProduct (fun i => X i j) ((f + w) - X.mulVec βL) / (n : ℝ) -
            dotProduct (fun i => X i j) w / (n : ℝ)|
        ≤ |dotProduct (fun i => X i j) ((f + w) - X.mulVec βL) / (n : ℝ)| +
          |dotProduct (fun i => X i j) w / (n : ℝ)| := abs_sub _ _
      _ ≤ r * colNorm X j + (1 / 2) * r * colNorm X j := add_le_add hk (hA j)
      _ = (3 / 2) * r * colNorm X j := by ring
      _ ≤ (3 / 2) * r * fMax X := by
          exact mul_le_mul_of_nonneg_left (colNorm_le_fMax X j) (by positivity)
      _ = 3 * r * fMax X / 2 := by ring
  · -- (B.3) sparsity bound
    have hlow : ∀ j ∈ support βL, (1 / 2) * r * fMin X ≤ |dotProduct (fun i => X i j) (f - X.mulVec βL) / (n : ℝ)| := by
      intro j hj
      have hnz : βL j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hk := (lasso_kkt hn X (f + w) (le_of_lt hr) βL hL j).1 hnz
      have hkeq : |dotProduct (fun i => X i j) ((f + w) - X.mulVec βL) / (n : ℝ)| = r * colNorm X j := by
        rw [hk, abs_mul, abs_of_pos (mul_pos hr (hcol j))]
        split_ifs <;> simp
      have hsplit : dotProduct (fun i => X i j) ((f + w) - X.mulVec βL) / (n : ℝ) =
          dotProduct (fun i => X i j) (f - X.mulVec βL) / (n : ℝ) +
          dotProduct (fun i => X i j) w / (n : ℝ) := by
        have : (f + w) - X.mulVec βL = (f - X.mulVec βL) + w := by ext i; simp; ring
        rw [this, dotProduct_add, add_div]
      have htri : r * colNorm X j ≤ |dotProduct (fun i => X i j) (f - X.mulVec βL) / (n : ℝ)| +
          |dotProduct (fun i => X i j) w / (n : ℝ)| := by
        rw [← hkeq, hsplit]; exact abs_add_le _ _
      have h1 : (1 / 2) * r * colNorm X j ≤ |dotProduct (fun i => X i j) (f - X.mulVec βL) / (n : ℝ)| := by
        linarith [hA j]
      have h2 : (1 / 2) * r * fMin X ≤ (1 / 2) * r * colNorm X j :=
        mul_le_mul_of_nonneg_left (fMin_le_colNorm X j) (by positivity)
      linarith
    have hsum_low : (sparsity βL : ℝ) * ((1 / 2) * r * fMin X) ^ 2 ≤
        (∑ j : Fin M, (dotProduct (fun i => X i j) (f - X.mulVec βL)) ^ 2) / ((n : ℝ) ^ 2) := by
      have h1 : (sparsity βL : ℝ) * ((1 / 2) * r * fMin X) ^ 2 =
          ∑ _j ∈ support βL, ((1 / 2) * r * fMin X) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]; rfl
      rw [h1, Finset.sum_div]
      calc ∑ _j ∈ support βL, ((1 / 2) * r * fMin X) ^ 2
          ≤ ∑ j ∈ support βL, (dotProduct (fun i => X i j) (f - X.mulVec βL) / (n : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            calc ((1 / 2) * r * fMin X) ^ 2
                ≤ |dotProduct (fun i => X i j) (f - X.mulVec βL) / (n : ℝ)| ^ 2 :=
                  pow_le_pow_left₀ (by positivity) (hlow j hj) 2
              _ = (dotProduct (fun i => X i j) (f - X.mulVec βL) / (n : ℝ)) ^ 2 := sq_abs _
        _ ≤ ∑ j : Fin M, (dotProduct (fun i => X i j) (f - X.mulVec βL) / (n : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        _ = ∑ j : Fin M, (dotProduct (fun i => X i j) (f - X.mulVec βL)) ^ 2 / (n : ℝ) ^ 2 :=
            Finset.sum_congr rfl fun j _ => div_pow _ _ 2
    have hup := sum_col_dot_sq_le_phiMax hn X (f - X.mulVec βL)
    rw [empNormSq_sub_comm] at hup
    have hcomb : (sparsity βL : ℝ) * ((1 / 2) * r * fMin X) ^ 2 ≤ phiMax X * empNormSq (X.mulVec βL - f) :=
      hsum_low.trans hup
    have hden : 0 < (fMin X) ^ 2 * r ^ 2 := by positivity
    have hrew : 4 * phiMax X / (fMin X) ^ 2 * (empNormSq (X.mulVec βL - f) / r ^ 2) =
        phiMax X * empNormSq (X.mulVec βL - f) / (((1 / 2) * r * fMin X) ^ 2) := by
      have hfmne := ne_of_gt hfm; have hrne := ne_of_gt hr; field_simp; ring
    rw [hrew, le_div_iff₀ (by positivity)]
    exact hcomb

-- Proof of claim_10 (Lemma B.1)
theorem prove_claim_10 : claim_10 := by
  intro Ω _ μ _ n M σ A X f W βL hn hM hσ hA hcol hW hL
  have hA0 : 0 < A := by have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  have hr := lassoR_pos hn hM hA0 hσ
  have hev := prob_eventA μ hn hM hσ hA0 X hcol hW
  refine hev.trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
  exact lemma_B1_det hn (by omega) X f (fun i => W i ω) hr hcol (hL ω) hω

-- Proof of claim_11 (Corollary B.2)
theorem prove_claim_11 : claim_11 := by
  intro Ω _ μ _ n M σ A X β W βL hn hM hσ hA hcol1 hW hL
  have hA0 : 0 < A := by have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  have hr := lassoR_pos hn hM hA0 hσ
  have hcol : ∀ j : Fin M, 0 < colNorm X j := fun j => by rw [hcol1 j]; norm_num
  have hev := prob_eventA μ hn hM hσ hA0 X hcol hW
  refine hev.trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
  have hB1 := (lemma_B1_det hn (by omega) X (X.mulVec β) (fun i => W i ω) hr hcol (hL ω) hω).1 β |>.1
  have hzero : empNormSq (X.mulVec β - X.mulVec β) = 0 := by simp [empNormSq]
  rw [hzero, zero_add] at hB1
  simp only [hcol1, one_mul] at hB1
  have henn := empNormSq_nonneg (X.mulVec (βL ω) - X.mulVec β)
  have hsum : ∑ j : Fin M, |βL ω j - β j| ≤ 4 * ∑ j ∈ support β, |βL ω j - β j| := by nlinarith
  have hsplit := l1Norm_restrict_add_compl (support β) (βL ω - β)
  rw [l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum,
      show l1Norm (βL ω - β) = ∑ j : Fin M, |βL ω j - β j| from rfl] at hsplit
  change l1Norm (restrictVec (support β)ᶜ (βL ω - β)) ≤ 3 * l1Norm (restrictVec (support β) (βL ω - β))
  rw [l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum]
  simp only [Pi.sub_apply] at hsplit ⊢
  linarith

-- Deterministic cone inequality for Dantzig selector (Lemma B.3 part 1)
private lemma dantzig_cone {n M : ℕ} {r : ℝ} {X : Matrix (Fin n) (Fin M) ℝ} {y : Fin n → ℝ}
    {β βD : Fin M → ℝ} (hβ : InDantzigSet X y r β) (hD : IsDantzigSol X y r βD) :
    l1Norm (restrictVec (support β)ᶜ (βD - β)) ≤ l1Norm (restrictVec (support β) (βD - β)) := by
  have hmin : l1Norm βD ≤ l1Norm β := hD.2 β hβ
  have h1 : l1Norm βD = l1Norm (restrictVec (support β) βD) + l1Norm (restrictVec (support β)ᶜ βD) :=
    (l1Norm_restrict_add_compl (support β) βD).symm
  have h2 : l1Norm β = l1Norm (restrictVec (support β) β) := by
    rw [l1Norm_restrict_eq_sum]; unfold l1Norm
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    simp [hj]
  have hcompl_eq : l1Norm (restrictVec (support β)ᶜ (βD - β)) = l1Norm (restrictVec (support β)ᶜ βD) := by
    rw [l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_compl, support, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    simp [hj]
  have htri : l1Norm (restrictVec (support β) β) - l1Norm (restrictVec (support β) βD) ≤
      l1Norm (restrictVec (support β) (βD - β)) := by
    rw [l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := abs_sub_abs_le_abs_sub (β j) (βD j)
    rw [abs_sub_comm] at this; exact this
  linarith

-- Deterministic dual bound for Dantzig selector on event B (Lemma B.3 part 2)
private lemma dantzig_dual_det {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (X : Matrix (Fin n) (Fin M) ℝ) (f w : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (hcol : ∀ j : Fin M, 0 < colNorm X j)
    {βD : Fin M → ℝ} (hD : InDantzigSet X (f + w) r βD)
    (hB : ∀ j : Fin M, |dotProduct (fun i => X i j) w / (n : ℝ)| ≤ r * colNorm X j) :
    linfNorm (fun j => dotProduct (fun i => X i j) (f - X.mulVec βD) / (n : ℝ)) ≤ 2 * r * fMax X := by
  have hfm := fMin_le_fMax hM X
  have hfm0 := fMin_pos_of_colNorm_pos hM X hcol
  have hfM0 : 0 ≤ fMax X := le_trans (le_of_lt hfm0) hfm
  rw [linfNorm_le_iff (by positivity)]
  intro j
  have hDj := hD j
  have hcj : 0 < colNorm X j := hcol j
  have hrew : dotProduct (fun i => X i j) ((f + w) - X.mulVec βD) / ((n : ℝ) * colNorm X j) =
      (dotProduct (fun i => X i j) ((f + w) - X.mulVec βD) / (n : ℝ)) / colNorm X j := by rw [div_div]
  rw [hrew, abs_div, abs_of_pos hcj, div_le_iff₀ hcj] at hDj
  have hsplit : dotProduct (fun i => X i j) (f - X.mulVec βD) / (n : ℝ) =
      dotProduct (fun i => X i j) ((f + w) - X.mulVec βD) / (n : ℝ) -
      dotProduct (fun i => X i j) w / (n : ℝ) := by
    have : f - X.mulVec βD = ((f + w) - X.mulVec βD) - w := by ext i; simp; ring
    rw [this, dotProduct_sub, sub_div]
  rw [hsplit]
  calc _ ≤ |dotProduct (fun i => X i j) ((f + w) - X.mulVec βD) / (n : ℝ)| +
          |dotProduct (fun i => X i j) w / (n : ℝ)| := abs_sub _ _
    _ ≤ r * colNorm X j + r * colNorm X j := add_le_add hDj (hB j)
    _ = 2 * r * colNorm X j := by ring
    _ ≤ 2 * r * fMax X := mul_le_mul_of_nonneg_left (colNorm_le_fMax X j) (by positivity)

-- Proof of claim_12 (Lemma B.3)
theorem prove_claim_12 : claim_12 := by
  refine ⟨fun n M r X y β βD hβ hD => dantzig_cone hβ hD, ?_⟩
  intro Ω _ μ _ n M σ A X f W βD hn hM hσ hA hcol hW hD
  have hA0 : 0 < A := by have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  have hr := lassoR_pos hn hM hA0 hσ
  have hev := prob_eventB μ hn hM hσ hA0 X hcol hW
  refine hev.trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
  exact dantzig_dual_det hn (by omega) X f (fun i => W i ω) hr hcol (hD ω).1 hω



-- ============================================================================
-- Part 5B: Theorems 5.1, 5.2, 6.1, Corollary 6.2, Prop 6.3, Theorems 7.1-7.3
-- ============================================================================

-- Deterministic Theorem 5.1 core (reused by both Theorem 5.1 and Proposition 6.3!)
private lemma thm51_det {n M : ℕ} {s : ℝ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (X : Matrix (Fin n) (Fin M) ℝ) (f w : Fin n → ℝ) {r : ℝ} (hr : 0 < r)
    (hcol : ∀ j : Fin M, 0 < colNorm X j) (hRE : AssumpRE X s 1)
    {βL βD : Fin M → ℝ} (hL : IsLassoSol X (f + w) r βL) (hD : IsDantzigSol X (f + w) r βD)
    (hA : ∀ j : Fin M, |dotProduct (fun i => X i j) w / (n : ℝ)| ≤ (1 / 2) * r * colNorm X j)
    (hsp : (sparsity βL : ℝ) ≤ s) :
    |empNormSq (X.mulVec βD - f) - empNormSq (X.mulVec βL - f)| ≤
      16 * r ^ 2 * (sparsity βL : ℝ) * (fMax X) ^ 2 / (kappaRE X s 1) ^ 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hB : ∀ j : Fin M, |dotProduct (fun i => X i j) w / (n : ℝ)| ≤ r * colNorm X j := fun j =>
    (hA j).trans (by have := hcol j; nlinarith)
  have hB1 := lemma_B1_det hn hM X f w hr hcol hL hA
  have hB3_dual := dantzig_dual_det hn hM X f w hr hcol hD.1 hB
  have hL_in_D : InDantzigSet X (f + w) r βL := lassoSol_inDantzigSet hn X (f + w) (le_of_lt hr) hcol hL
  let δ : Fin M → ℝ := βL - βD
  let J₀ := support βL
  have hcone_neg : l1Norm (restrictVec J₀ᶜ (βD - βL)) ≤ l1Norm (restrictVec J₀ (βD - βL)) :=
    dantzig_cone hL_in_D hD
  have hcone : l1Norm (restrictVec J₀ᶜ δ) ≤ 1 * l1Norm (restrictVec J₀ δ) := by
    rw [one_mul]
    have hneg : ∀ J : Finset (Fin M), l1Norm (restrictVec J δ) = l1Norm (restrictVec J (βD - βL)) := fun J => by
      rw [l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [δ, Pi.sub_apply, abs_sub_comm]
    rw [hneg J₀ᶜ, hneg J₀]; exact hcone_neg
  have hre_ineq : kappaRE X s 1 * l2Norm (restrictVec J₀ δ) ≤ empNorm (X.mulVec δ) :=
    kappaRE_mul_le X hsp hcone
  have hl1_le : l1Norm δ ≤ 2 * Real.sqrt (sparsity βL : ℝ) / kappaRE X s 1 * empNorm (X.mulVec δ) := by
    have h1 : l1Norm δ ≤ 2 * l1Norm (restrictVec J₀ δ) := by
      have := l1Norm_restrict_add_compl J₀ δ; linarith
    have h2 : l1Norm (restrictVec J₀ δ) ≤ Real.sqrt (sparsity βL : ℝ) * l2Norm (restrictVec J₀ δ) :=
      l1Norm_restrict_le_sqrt_card_mul_l2 J₀ δ
    have hκ : 0 < kappaRE X s 1 := hRE
    have h3 : l2Norm (restrictVec J₀ δ) ≤ empNorm (X.mulVec δ) / kappaRE X s 1 :=
      (le_div_iff₀ hκ).mpr (by linarith)
    calc l1Norm δ ≤ 2 * (Real.sqrt (sparsity βL : ℝ) * l2Norm (restrictVec J₀ δ)) := by linarith
      _ ≤ 2 * (Real.sqrt (sparsity βL : ℝ) * (empNorm (X.mulVec δ) / kappaRE X s 1)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hfm : 0 ≤ fMax X := le_trans (empNorm_nonneg _) (colNorm_le_fMax X ⟨0, by omega⟩)
  -- Helper identity: empNormSq (X β₁ - f) - empNormSq (X β₂ - f) ≤ 2 |β₂ - β₁|_1 |X^T (f - X β₁)/n|_∞ - empNormSq (X (β₂ - β₁))
  have hdiff_id : ∀ (β₁ β₂ : Fin M → ℝ),
      empNormSq (X.mulVec β₁ - f) - empNormSq (X.mulVec β₂ - f) ≤
        2 * l1Norm (β₂ - β₁) * linfNorm (fun j => dotProduct (fun i => X i j) (f - X.mulVec β₁) / (n : ℝ)) -
        empNormSq (X.mulVec (β₂ - β₁)) := fun β₁ β₂ => by
    have hexp : empNormSq (X.mulVec β₂ - f) =
        empNormSq (X.mulVec β₁ - f) - 2 * dotProduct (X.mulVec (β₂ - β₁)) (f - X.mulVec β₁) / (n : ℝ) +
        empNormSq (X.mulVec (β₂ - β₁)) := by
      have h1 : X.mulVec β₂ - f = X.mulVec (β₂ - β₁) - (f - X.mulVec β₁) := by
        rw [Matrix.mulVec_sub]; ext i; simp
      rw [h1, empNormSq_sub_expand, empNormSq_sub_comm f (X.mulVec β₁)]; ring
    have hdot : dotProduct (X.mulVec (β₂ - β₁)) (f - X.mulVec β₁) / (n : ℝ) =
        dotProduct (fun j => dotProduct (fun i => X i j) (f - X.mulVec β₁) / (n : ℝ)) (β₂ - β₁) := by
      rw [dotProduct_mulVec_comm, Finset.sum_div]; unfold dotProduct
      refine Finset.sum_congr rfl fun j _ => by ring
    have hbd := (le_abs_self _).trans (abs_dotProduct_le_linf_mul_l1
      (fun j => dotProduct (fun i => X i j) (f - X.mulVec β₁) / (n : ℝ)) (β₂ - β₁))
    rw [← hdot] at hbd
    rw [mul_div_assoc] at hexp
    have hcomm : linfNorm (fun j => dotProduct (fun i => X i j) (f - X.mulVec β₁) / (n : ℝ)) * l1Norm (β₂ - β₁) =
        l1Norm (β₂ - β₁) * linfNorm (fun j => dotProduct (fun i => X i j) (f - X.mulVec β₁) / (n : ℝ)) := mul_comm _ _
    linarith
  have hquad_max : ∀ (a x : ℝ), a * x - x ^ 2 ≤ a ^ 2 / 4 := fun a x => by nlinarith [sq_nonneg (x - a / 2)]
  rw [abs_le]; constructor
  · -- Lower bound: -(RHS) ≤ empNormSq (X βD - f) - empNormSq (X βL - f), i.e., L - D ≤ RHS
    have h1 := hdiff_id βL βD
    have hneg_l1 : l1Norm (βD - βL) = l1Norm δ := by
      unfold l1Norm; refine Finset.sum_congr rfl fun j _ => by simp only [δ, Pi.sub_apply, abs_sub_comm]
    have hneg_emp : empNormSq (X.mulVec (βD - βL)) = empNormSq (X.mulVec δ) := by
      have : X.mulVec (βD - βL) = -X.mulVec δ := by rw [← Matrix.mulVec_neg]; congr 1; ext j; simp [δ]
      rw [this, empNormSq_neg]
    rw [hneg_l1, hneg_emp] at h1
    have h2 : empNormSq (X.mulVec βL - f) - empNormSq (X.mulVec βD - f) ≤
        3 * r * fMax X * l1Norm δ - (empNorm (X.mulVec δ)) ^ 2 := by
      rw [empNorm_sq]
      have hmul : 2 * l1Norm δ * linfNorm (fun j => dotProduct (fun i => X i j) (f - X.mulVec βL) / (n : ℝ)) ≤
          2 * l1Norm δ * (3 * r * fMax X / 2) :=
        mul_le_mul_of_nonneg_left hB1.2.1 (by linarith [l1Norm_nonneg δ])
      linarith
    have h3 : 3 * r * fMax X * l1Norm δ - (empNorm (X.mulVec δ)) ^ 2 ≤
        (6 * r * fMax X * Real.sqrt (sparsity βL : ℝ) / kappaRE X s 1) * empNorm (X.mulVec δ) -
        (empNorm (X.mulVec δ)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hl1_le (by positivity : 0 ≤ 3 * r * fMax X)
      have heq : 3 * r * fMax X * (2 * Real.sqrt (sparsity βL : ℝ) / kappaRE X s 1 * empNorm (X.mulVec δ)) =
          (6 * r * fMax X * Real.sqrt (sparsity βL : ℝ) / kappaRE X s 1) * empNorm (X.mulVec δ) := by ring
      linarith
    have h4 := hquad_max (6 * r * fMax X * Real.sqrt (sparsity βL : ℝ) / kappaRE X s 1) (empNorm (X.mulVec δ))
    have hsq : (6 * r * fMax X * Real.sqrt (sparsity βL : ℝ) / kappaRE X s 1) ^ 2 / 4 =
        9 * r ^ 2 * (sparsity βL : ℝ) * (fMax X) ^ 2 / (kappaRE X s 1) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    have hle16 : 9 * r ^ 2 * (sparsity βL : ℝ) * (fMax X) ^ 2 / (kappaRE X s 1) ^ 2 ≤
        16 * r ^ 2 * (sparsity βL : ℝ) * (fMax X) ^ 2 / (kappaRE X s 1) ^ 2 := by
      have hnn : 0 ≤ r ^ 2 * (sparsity βL : ℝ) * (fMax X) ^ 2 / (kappaRE X s 1) ^ 2 := by positivity
      have he1 : 9 * r ^ 2 * (sparsity βL : ℝ) * (fMax X) ^ 2 / (kappaRE X s 1) ^ 2 =
          9 * (r ^ 2 * (sparsity βL : ℝ) * (fMax X) ^ 2 / (kappaRE X s 1) ^ 2) := by ring
      have he2 : 16 * r ^ 2 * (sparsity βL : ℝ) * (fMax X) ^ 2 / (kappaRE X s 1) ^ 2 =
          16 * (r ^ 2 * (sparsity βL : ℝ) * (fMax X) ^ 2 / (kappaRE X s 1) ^ 2) := by ring
      linarith
    linarith
  · -- Upper bound: empNormSq (X βD - f) - empNormSq (X βL - f) ≤ RHS
    have h1 := hdiff_id βD βL
    have h2 : empNormSq (X.mulVec βD - f) - empNormSq (X.mulVec βL - f) ≤
        4 * r * fMax X * l1Norm δ - (empNorm (X.mulVec δ)) ^ 2 := by
      rw [empNorm_sq]
      have hmul : 2 * l1Norm δ * linfNorm (fun j => dotProduct (fun i => X i j) (f - X.mulVec βD) / (n : ℝ)) ≤
          2 * l1Norm δ * (2 * r * fMax X) :=
        mul_le_mul_of_nonneg_left hB3_dual (by linarith [l1Norm_nonneg δ])
      linarith
    have h3 : 4 * r * fMax X * l1Norm δ - (empNorm (X.mulVec δ)) ^ 2 ≤
        (8 * r * fMax X * Real.sqrt (sparsity βL : ℝ) / kappaRE X s 1) * empNorm (X.mulVec δ) -
        (empNorm (X.mulVec δ)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hl1_le (by positivity : 0 ≤ 4 * r * fMax X)
      have heq : 4 * r * fMax X * (2 * Real.sqrt (sparsity βL : ℝ) / kappaRE X s 1 * empNorm (X.mulVec δ)) =
          (8 * r * fMax X * Real.sqrt (sparsity βL : ℝ) / kappaRE X s 1) * empNorm (X.mulVec δ) := by ring
      linarith
    have h4 := hquad_max (8 * r * fMax X * Real.sqrt (sparsity βL : ℝ) / kappaRE X s 1) (empNorm (X.mulVec δ))
    have hsq : (8 * r * fMax X * Real.sqrt (sparsity βL : ℝ) / kappaRE X s 1) ^ 2 / 4 =
        16 * r ^ 2 * (sparsity βL : ℝ) * (fMax X) ^ 2 / (kappaRE X s 1) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    linarith

-- Proof of claim_2 (Theorem 5.1)
theorem prove_claim_2 : claim_2 := by
  intro Ω _ μ _ n M s σ A X f W βL βD hn hM hs hsM hσ hA hcol hW hRE hL hD
  have hA0 : 0 < A := by have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  have hr := lassoR_pos hn hM hA0 hσ
  have hev := prob_eventA μ hn hM hσ hA0 X hcol hW
  refine hev.trans (MeasureTheory.measureReal_mono fun ω hω hsp => ?_)
  have h := thm51_det hn (by omega) X f (fun i => W i ω) hr hcol hRE (hL ω) (hD ω) hω (by exact_mod_cast hsp)
  rw [lassoR_sq hn hM] at h
  calc _ ≤ _ := h
    _ = _ := by ring

-- Proof of claim_3 (Theorem 5.2)
theorem prove_claim_3 : claim_3 := by
  intro Ω _ μ _ n M s σ A X f W βL βD hn hM hs hsM hσ hA hcol1 hW hRE hL hD
  have hA0 : 0 < A := by have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  let r : ℝ := lassoR n M A σ
  have hr : 0 < r := lassoR_pos hn hM hA0 hσ
  have hcol : ∀ j : Fin M, 0 < colNorm X j := fun j => by rw [hcol1 j]; norm_num
  have hfm : fMax X = 1 := fMax_eq_one_of_unit (by omega) X hcol1
  have hev := prob_eventA μ hn hM hσ hA0 X hcol hW
  refine hev.trans (MeasureTheory.measureReal_mono fun ω hω hsp => ?_)
  have hB1 := lemma_B1_det hn (by omega) X f (fun i => W i ω) hr hcol (hL ω) hω
  let δ : Fin M → ℝ := βL ω - βD ω
  let J₀ := support (βD ω)
  have h1 := (hB1.1 (βD ω)).1
  simp only [hcol1, one_mul] at h1
  have hl1_bd : r * l1Norm δ ≤ empNormSq (X.mulVec (βD ω) - f) + 4 * r * l1Norm (restrictVec J₀ δ) := by
    have hnn := empNormSq_nonneg (X.mulVec (βL ω) - f)
    rw [l1Norm_restrict_eq_sum]; unfold l1Norm; dsimp only [J₀, δ]; simp only [Pi.sub_apply] at *; linarith
  -- Dual upper bound: empNormSq (X βL - f) ≤ empNormSq (X βD - f) + 3 r |δ|_1 - empNormSq (X δ)
  have hdual : empNormSq (X.mulVec (βL ω) - f) ≤
      empNormSq (X.mulVec (βD ω) - f) + 3 * r * l1Norm δ - empNormSq (X.mulVec δ) := by
    have hexp : empNormSq (X.mulVec (βD ω) - f) =
        empNormSq (X.mulVec (βL ω) - f) + 2 * dotProduct (X.mulVec δ) (f - X.mulVec (βL ω)) / (n : ℝ) +
        empNormSq (X.mulVec δ) := by
      have hsub : X.mulVec (βD ω) - f = (-X.mulVec δ) - (f - X.mulVec (βL ω)) := by
        rw [← Matrix.mulVec_neg]; ext i; simp [δ, Matrix.mulVec_sub]
      rw [hsub, empNormSq_sub_expand, empNormSq_neg, empNormSq_sub_comm f (X.mulVec (βL ω)), neg_dotProduct]; ring
    have hdot : |dotProduct (X.mulVec δ) (f - X.mulVec (βL ω)) / (n : ℝ)| ≤ (3 * r / 2) * l1Norm δ := by
      have hrew : dotProduct (X.mulVec δ) (f - X.mulVec (βL ω)) / (n : ℝ) =
          dotProduct (fun j => dotProduct (fun i => X i j) (f - X.mulVec (βL ω)) / (n : ℝ)) δ := by
        rw [dotProduct_mulVec_comm, Finset.sum_div]; unfold dotProduct
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]
      have hbd := abs_dotProduct_le_linf_mul_l1
        (fun j => dotProduct (fun i => X i j) (f - X.mulVec (βL ω)) / (n : ℝ)) δ
      have h21 := hB1.2.1; rw [hfm, mul_one] at h21
      exact hbd.trans (mul_le_mul_of_nonneg_right h21 (l1Norm_nonneg δ))
    have hab := (abs_le.mp hdot).1
    rw [mul_div_assoc] at hexp
    linarith
  by_cases hcase : 2 * r * l1Norm (restrictVec J₀ δ) < empNormSq (X.mulVec (βD ω) - f)
  · -- Case (i): r |δ|_1 ≤ 3 empNormSq (X βD - f)
    have h10 : empNormSq (X.mulVec (βL ω) - f) ≤ 10 * empNormSq (X.mulVec (βD ω) - f) := by
      linarith [empNormSq_nonneg (X.mulVec δ)]
    have hnn : 0 ≤ 81 * A ^ 2 * ((sparsity (βD ω) : ℝ) * σ ^ 2 / (n : ℝ)) *
        (Real.log (M : ℝ) / (kappaRE X (s : ℝ) 5) ^ 2) := by
      have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
      positivity
    linarith
  · -- Case (ii): |δ|_1 ≤ 6 |δ_{J₀}|_1 ⇒ |δ_{J₀ᶜ}|_1 ≤ 5 |δ_{J₀}|_1
    have hge : empNormSq (X.mulVec (βD ω) - f) ≤ 2 * r * l1Norm (restrictVec J₀ δ) := le_of_not_gt hcase
    have hle6 : l1Norm δ ≤ 6 * l1Norm (restrictVec J₀ δ) := by nlinarith
    have hcone : l1Norm (restrictVec J₀ᶜ δ) ≤ 5 * l1Norm (restrictVec J₀ δ) := by
      have := l1Norm_restrict_add_compl J₀ δ; linarith
    have hre : kappaRE X (s : ℝ) 5 * l2Norm (restrictVec J₀ δ) ≤ empNorm (X.mulVec δ) :=
      kappaRE_mul_le X (by exact_mod_cast hsp) hcone
    have hκ : 0 < kappaRE X (s : ℝ) 5 := hRE
    have hl1_emp : l1Norm δ ≤ 6 * Real.sqrt (sparsity (βD ω) : ℝ) / kappaRE X (s : ℝ) 5 * empNorm (X.mulVec δ) := by
      have hcs : l1Norm (restrictVec J₀ δ) ≤ Real.sqrt (sparsity (βD ω) : ℝ) * l2Norm (restrictVec J₀ δ) :=
        l1Norm_restrict_le_sqrt_card_mul_l2 J₀ δ
      have hl2 : l2Norm (restrictVec J₀ δ) ≤ empNorm (X.mulVec δ) / kappaRE X (s : ℝ) 5 :=
        (le_div_iff₀ hκ).mpr (by linarith)
      calc l1Norm δ ≤ 6 * (Real.sqrt (sparsity (βD ω) : ℝ) * l2Norm (restrictVec J₀ δ)) := by linarith
        _ ≤ 6 * (Real.sqrt (sparsity (βD ω) : ℝ) * (empNorm (X.mulVec δ) / kappaRE X (s : ℝ) 5)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2 (Real.sqrt_nonneg _)) (by norm_num)
        _ = _ := by ring
    have hquad : 3 * r * l1Norm δ - empNormSq (X.mulVec δ) ≤
        81 * r ^ 2 * (sparsity (βD ω) : ℝ) / (kappaRE X (s : ℝ) 5) ^ 2 := by
      rw [← empNorm_sq (X.mulVec δ)]
      have hmul : 3 * r * l1Norm δ ≤
          (18 * r * Real.sqrt (sparsity (βD ω) : ℝ) / kappaRE X (s : ℝ) 5) * empNorm (X.mulVec δ) := by
        have h1' := mul_le_mul_of_nonneg_left hl1_emp (by positivity : 0 ≤ 3 * r)
        have heq' : 3 * r * (6 * Real.sqrt (sparsity (βD ω) : ℝ) / kappaRE X (s : ℝ) 5 * empNorm (X.mulVec δ)) =
            (18 * r * Real.sqrt (sparsity (βD ω) : ℝ) / kappaRE X (s : ℝ) 5) * empNorm (X.mulVec δ) := by ring
        linarith
      have hsq : (18 * r * Real.sqrt (sparsity (βD ω) : ℝ) / kappaRE X (s : ℝ) 5) * empNorm (X.mulVec δ) -
            (empNorm (X.mulVec δ)) ^ 2 ≤
          (18 * r * Real.sqrt (sparsity (βD ω) : ℝ) / kappaRE X (s : ℝ) 5) ^ 2 / 4 := by
        nlinarith [sq_nonneg (empNorm (X.mulVec δ) -
          (18 * r * Real.sqrt (sparsity (βD ω) : ℝ) / kappaRE X (s : ℝ) 5) / 2)]
      have heq : (18 * r * Real.sqrt (sparsity (βD ω) : ℝ) / kappaRE X (s : ℝ) 5) ^ 2 / 4 =
          81 * r ^ 2 * (sparsity (βD ω) : ℝ) / (kappaRE X (s : ℝ) 5) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      linarith
    have hr2 := lassoR_sq (A := A) (σ := σ) hn hM
    have hnnD := empNormSq_nonneg (X.mulVec (βD ω) - f)
    have hrhs : 81 * r ^ 2 * (sparsity (βD ω) : ℝ) / (kappaRE X (s : ℝ) 5) ^ 2 =
        81 * A ^ 2 * ((sparsity (βD ω) : ℝ) * σ ^ 2 / (n : ℝ)) *
          (Real.log (M : ℝ) / (kappaRE X (s : ℝ) 5) ^ 2) := by
      change 81 * (lassoR n M A σ) ^ 2 * _ / _ = _; rw [hr2]; ring
    linarith

-- Shared deterministic oracle inequality for Lasso at any β satisfying local RE with constant γ > 0
private lemma lasso_oracle_point {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (X : Matrix (Fin n) (Fin M) ℝ) (f w : Fin n → ℝ) {r ε γ : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hγ : 0 < γ)
    (hcol : ∀ j : Fin M, 0 < colNorm X j)
    {βL : Fin M → ℝ} (hL : IsLassoSol X (f + w) r βL)
    (hA : ∀ j : Fin M, |dotProduct (fun i => X i j) w / (n : ℝ)| ≤ (1 / 2) * r * colNorm X j)
    (β : Fin M → ℝ)
    (hre_β : ∀ δ : Fin M → ℝ, δ ≠ 0 →
      l1Norm (restrictVec (support β)ᶜ δ) ≤ ((3 + 4 / ε) * fMax X / fMin X) * l1Norm (restrictVec (support β) δ) →
      γ * l2Norm (restrictVec (support β) δ) ≤ empNorm (X.mulVec δ)) :
    empNormSq (X.mulVec βL - f) ≤
      (1 + ε) * empNormSq (X.mulVec β - f) +
        (4 * (ε + 2) ^ 2 / ε) * ((fMax X) ^ 2 * r ^ 2 / γ ^ 2) * (sparsity β : ℝ) := by
  have hB1 := (lemma_B1_det hn hM X f w hr hcol hL hA).1 β
  have hfm : 0 < fMin X := fMin_pos_of_colNorm_pos hM X hcol
  have hfm_le : fMin X ≤ fMax X := fMin_le_fMax hM X
  have hfM : 0 < fMax X := lt_of_lt_of_le hfm hfm_le
  let J₀ := support β
  let Δ : Fin M → ℝ := fun j => colNorm X j * (βL j - β j)
  have hΔ_l1 : l1Norm Δ = ∑ j : Fin M, colNorm X j * |βL j - β j| := by
    unfold l1Norm; refine Finset.sum_congr rfl fun j _ => by
      dsimp only [Δ]; rw [abs_mul, abs_of_pos (hcol j)]
  have hΔ_J₀ : l1Norm (restrictVec J₀ Δ) = ∑ j ∈ J₀, colNorm X j * |βL j - β j| := by
    rw [l1Norm_restrict_eq_sum]; refine Finset.sum_congr rfl fun j _ => by
      dsimp only [Δ]; rw [abs_mul, abs_of_pos (hcol j)]
  have hΔ_l2 : l2Norm (restrictVec J₀ Δ) = Real.sqrt (∑ j ∈ J₀, (colNorm X j) ^ 2 * |βL j - β j| ^ 2) := by
    unfold l2Norm; rw [l2NormSq_restrict_eq_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ => by dsimp only [Δ]; rw [mul_pow, sq_abs]
  have h1 : empNormSq (X.mulVec βL - f) + r * l1Norm Δ ≤
      empNormSq (X.mulVec β - f) + 4 * r * l1Norm (restrictVec J₀ Δ) := by
    rw [hΔ_l1, hΔ_J₀]; exact hB1.1
  have h2 : empNormSq (X.mulVec βL - f) ≤
      empNormSq (X.mulVec β - f) + 4 * r * Real.sqrt (sparsity β : ℝ) * l2Norm (restrictVec J₀ Δ) := by
    rw [hΔ_l2]; have hnn : 0 ≤ r * ∑ j : Fin M, colNorm X j * |βL j - β j| :=
      mul_nonneg (le_of_lt hr) (Finset.sum_nonneg fun j _ => mul_nonneg (empNorm_nonneg _) (abs_nonneg _))
    linarith [hB1.1, hB1.2]
  have hCnn : 0 ≤ (4 * (ε + 2) ^ 2 / ε) * ((fMax X) ^ 2 * r ^ 2 / γ ^ 2) * (sparsity β : ℝ) := by positivity
  by_cases hcase : 4 * r * l1Norm (restrictVec J₀ Δ) ≤ ε * empNormSq (X.mulVec β - f)
  · have hnn : 0 ≤ r * l1Norm Δ := mul_nonneg (le_of_lt hr) (l1Norm_nonneg Δ)
    linarith
  · push Not at hcase
    -- Cone condition for Δ, transferred to δ' = βL - β
    have hconeΔ : l1Norm (restrictVec J₀ᶜ Δ) ≤ (3 + 4 / ε) * l1Norm (restrictVec J₀ Δ) := by
      have hB_lt' : empNormSq (X.mulVec β - f) < (4 / ε) * (r * l1Norm (restrictVec J₀ Δ)) := by
        have : ε * empNormSq (X.mulVec β - f) < 4 * (r * l1Norm (restrictVec J₀ Δ)) := by linarith
        rw [div_mul_eq_mul_div, lt_div_iff₀ hε]; linarith
      have hrΔ : r * l1Norm Δ ≤ (4 + 4 / ε) * (r * l1Norm (restrictVec J₀ Δ)) := by
        have := empNormSq_nonneg (X.mulVec βL - f); linarith
      have hl1_le : l1Norm Δ ≤ (4 + 4 / ε) * l1Norm (restrictVec J₀ Δ) := by nlinarith
      have hsplit := l1Norm_restrict_add_compl J₀ Δ
      linarith
    let δ' : Fin M → ℝ := βL - β
    have hcone' : l1Norm (restrictVec J₀ᶜ δ') ≤
        ((3 + 4 / ε) * fMax X / fMin X) * l1Norm (restrictVec J₀ δ') := by
      have hL : fMin X * l1Norm (restrictVec J₀ᶜ δ') ≤ l1Norm (restrictVec J₀ᶜ Δ) := by
        rw [l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        dsimp only [Δ, δ', Pi.sub_apply]; rw [abs_mul, abs_of_pos (hcol j)]
        exact mul_le_mul_of_nonneg_right (fMin_le_colNorm X j) (abs_nonneg _)
      have hR : l1Norm (restrictVec J₀ Δ) ≤ fMax X * l1Norm (restrictVec J₀ δ') := by
        rw [l1Norm_restrict_eq_sum, l1Norm_restrict_eq_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        dsimp only [Δ, δ', Pi.sub_apply]; rw [abs_mul, abs_of_pos (hcol j)]
        exact mul_le_mul_of_nonneg_right (colNorm_le_fMax X j) (abs_nonneg _)
      have hc0 : 0 < 3 + 4 / ε := by positivity
      have hmul : fMin X * l1Norm (restrictVec J₀ᶜ δ') ≤ (3 + 4 / ε) * (fMax X * l1Norm (restrictVec J₀ δ')) :=
        hL.trans (hconeΔ.trans (mul_le_mul_of_nonneg_left hR (le_of_lt hc0)))
      rw [div_mul_eq_mul_div, le_div_iff₀' hfm]
      linarith
    have hre_δ' : γ * l2Norm (restrictVec J₀ δ') ≤ empNorm (X.mulVec δ') := by
      by_cases h0 : δ' = 0
      · rw [h0]; simp [restrictVec, l2Norm, l2NormSq, empNorm, empNormSq]
      · exact hre_β δ' h0 hcone'
    have hl2_Δ : l2Norm (restrictVec J₀ Δ) ≤ fMax X * l2Norm (restrictVec J₀ δ') := by
      unfold l2Norm
      rw [← Real.sqrt_sq (le_of_lt hfM), ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [l2NormSq_restrict_eq_sum, l2NormSq_restrict_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      dsimp only [Δ, δ', Pi.sub_apply]; rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (empNorm_nonneg _) (colNorm_le_fMax X j) 2) (sq_nonneg _)
    have htri : empNorm (X.mulVec δ') ≤ empNorm (X.mulVec βL - f) + empNorm (X.mulVec β - f) := by
      have heq : X.mulVec δ' = (X.mulVec βL - f) - (X.mulVec β - f) := by
        rw [Matrix.mulVec_sub]; ext i; simp [δ']
      have h1' : (X.mulVec βL - f) - (X.mulVec β - f) = (X.mulVec βL - f) + -(X.mulVec β - f) := sub_eq_add_neg _ _
      rw [heq, h1']
      have hneg : empNorm (-(X.mulVec β - f)) = empNorm (X.mulVec β - f) := by
        unfold empNorm; rw [empNormSq_neg]
      rw [← hneg]; exact empNorm_add_le _ _
    let L := empNorm (X.mulVec βL - f)
    let B := empNorm (X.mulVec β - f)
    let D := r * fMax X * Real.sqrt (sparsity β : ℝ) / γ
    have hkey : L ^ 2 ≤ B ^ 2 + 4 * D * (L + B) := by
      have hL2 : L ^ 2 = empNormSq (X.mulVec βL - f) := empNorm_sq _
      have hB2 : B ^ 2 = empNormSq (X.mulVec β - f) := empNorm_sq _
      have hl2_emp : l2Norm (restrictVec J₀ Δ) ≤ fMax X / γ * (L + B) := by
        have h1' : l2Norm (restrictVec J₀ δ') ≤ (L + B) / γ :=
          (le_div_iff₀ hγ).mpr (by linarith)
        calc l2Norm (restrictVec J₀ Δ) ≤ fMax X * ((L + B) / γ) :=
              hl2_Δ.trans (mul_le_mul_of_nonneg_left h1' (le_of_lt hfM))
          _ = fMax X / γ * (L + B) := by ring
      have hmul : 4 * r * Real.sqrt (sparsity β : ℝ) * l2Norm (restrictVec J₀ Δ) ≤ 4 * D * (L + B) := by
        have h1' := mul_le_mul_of_nonneg_left hl2_emp (by positivity : 0 ≤ 4 * r * Real.sqrt (sparsity β : ℝ))
        have heq : 4 * r * Real.sqrt (sparsity β : ℝ) * (fMax X / γ * (L + B)) = 4 * D * (L + B) := by
          dsimp only [D]; ring
        linarith
      linarith
    -- Decouple with b = 1 + 2 / ε > 1
    let b : ℝ := 1 + 2 / ε
    have hb1 : 1 < b := by dsimp only [b]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hε]
    have hb0 : 0 < b := by linarith
    have hdec1 : 4 * D * L ≤ 4 * b * D ^ 2 + L ^ 2 / b := by
      have := sq_nonneg (L / Real.sqrt b - 2 * Real.sqrt b * D)
      have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt (le_of_lt hb0)
      have hmul : (L / Real.sqrt b - 2 * Real.sqrt b * D) ^ 2 =
          L ^ 2 / b - 4 * D * L + 4 * b * D ^ 2 := by
        have hne : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb0)
        field_simp; rw [show Real.sqrt b ^ 2 = b from hsq]; ring
      linarith
    have hdec2 : 4 * D * B ≤ 4 * b * D ^ 2 + B ^ 2 / b := by
      have := sq_nonneg (B / Real.sqrt b - 2 * Real.sqrt b * D)
      have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt (le_of_lt hb0)
      have hmul : (B / Real.sqrt b - 2 * Real.sqrt b * D) ^ 2 =
          B ^ 2 / b - 4 * D * B + 4 * b * D ^ 2 := by
        have hne : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb0)
        field_simp; rw [show Real.sqrt b ^ 2 = b from hsq]; ring
      linarith
    have hcomb : (1 - 1 / b) * L ^ 2 ≤ (1 + 1 / b) * B ^ 2 + 8 * b * D ^ 2 := by
      linarith [show (1 - 1 / b) * L ^ 2 = L ^ 2 - L ^ 2 / b by ring,
                show (1 + 1 / b) * B ^ 2 = B ^ 2 + B ^ 2 / b by ring,
                show 4 * D * (L + B) = 4 * D * L + 4 * D * B by ring]
    have h1b_pos : 0 < 1 - 1 / b := by rw [sub_pos, div_lt_one hb0]; exact hb1
    have hL2_le : L ^ 2 ≤ ((1 + 1 / b) / (1 - 1 / b)) * B ^ 2 + (8 * b / (1 - 1 / b)) * D ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt h1b_pos)
      rw [mul_div_cancel_left₀ _ (ne_of_gt h1b_pos), add_div, mul_div_right_comm, mul_div_right_comm] at hdiv
      exact hdiv
    have hcoef1 : (1 + 1 / b) / (1 - 1 / b) = 1 + ε := by
      dsimp only [b]; have hεne := ne_of_gt hε; have h2ne : ε + 2 ≠ 0 := by linarith
      field_simp; ring
    have hcoef2 : 8 * b / (1 - 1 / b) = 4 * (ε + 2) ^ 2 / ε := by
      dsimp only [b]; have hεne := ne_of_gt hε; have h2ne : ε + 2 ≠ 0 := by linarith
      field_simp; ring
    have hD2 : D ^ 2 = ((fMax X) ^ 2 * r ^ 2 / γ ^ 2) * (sparsity β : ℝ) := by
      dsimp only [D]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    rw [hcoef1, hcoef2, hD2, empNorm_sq, empNorm_sq] at hL2_le
    linarith

-- Proof of claim_4 (Theorem 6.1)
theorem prove_claim_4 : claim_4 := by
  intro ε hε
  refine ⟨4 * (ε + 2) ^ 2 / ε, by positivity, ?_⟩
  intro Ω _ μ _ n M s σ A X f W βL hn hM hs hsM hσ hA hcol hW hRE hL
  have hA0 : 0 < A := by have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  have hr := lassoR_pos hn hM hA0 hσ
  have hev := prob_eventA μ hn hM hσ hA0 X hcol hW
  refine hev.trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
  let c₀ := (3 + 4 / ε) * fMax X / fMin X
  let κ := kappaRE X (s : ℝ) c₀
  let S : Set ℝ := { t : ℝ | ∃ β : Fin M → ℝ, sparsity β ≤ s ∧
    t = empNormSq (X.mulVec β - f) +
      ((4 * (ε + 2) ^ 2 / ε) * (fMax X) ^ 2 * A ^ 2 * σ ^ 2 / κ ^ 2) *
        ((sparsity β : ℝ) * Real.log (M : ℝ) / (n : ℝ)) }
  have hSne : S.Nonempty := ⟨_, 0, by simp [sparsity, support], rfl⟩
  have hle_inf : empNormSq (X.mulVec (βL ω) - f) / (1 + ε) ≤ sInf S := by
    refine le_csInf hSne ?_
    rintro _ ⟨β, hβs, rfl⟩
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]
    have hpt := lasso_oracle_point hn (by omega) X f (fun i => W i ω) hr hε hRE hcol (hL ω) hω β
      (fun δ _ hcone => kappaRE_mul_le X (by exact_mod_cast hβs) hcone)
    rw [lassoR_sq hn hM] at hpt
    have hnn : 0 ≤ (4 * (ε + 2) ^ 2 / ε) * ((fMax X) ^ 2 * (A ^ 2 * σ ^ 2 * (Real.log (M : ℝ) / (n : ℝ))) / κ ^ 2) *
        (sparsity β : ℝ) := by
      have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
      positivity
    have hrew : (empNormSq (X.mulVec β - f) +
          ((4 * (ε + 2) ^ 2 / ε) * (fMax X) ^ 2 * A ^ 2 * σ ^ 2 / κ ^ 2) *
            ((sparsity β : ℝ) * Real.log (M : ℝ) / (n : ℝ))) * (1 + ε) =
        (1 + ε) * empNormSq (X.mulVec β - f) +
          (1 + ε) * ((4 * (ε + 2) ^ 2 / ε) * ((fMax X) ^ 2 * (A ^ 2 * σ ^ 2 * (Real.log (M : ℝ) / (n : ℝ))) / κ ^ 2) *
            (sparsity β : ℝ)) := by ring
    rw [hrew]; nlinarith
  exact (div_le_iff₀' (by linarith : (0 : ℝ) < 1 + ε)).mp hle_inf

-- Proof of claim_5 (Corollary 6.2)
theorem prove_claim_5 : claim_5 := by
  intro ε hε
  refine ⟨4 * (ε + 2) ^ 2 / ε, by positivity, ?_⟩
  intro Ω _ μ _ n M s σ A γ X f W βL hn hM hs hsM hσ hA hγ hcol hW hL
  have hA0 : 0 < A := by have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  have hr := lassoR_pos hn hM hA0 hσ
  have hev := prob_eventA μ hn hM hσ hA0 X hcol hW
  refine hev.trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
  let c₀ := (3 + 4 / ε) * fMax X / fMin X
  let S : Set ℝ := { t : ℝ | ∃ β ∈ LambdaSet X s γ c₀,
    t = empNormSq (X.mulVec β - f) +
      ((4 * (ε + 2) ^ 2 / ε) * (fMax X) ^ 2 * A ^ 2 * σ ^ 2 / γ ^ 2) *
        ((sparsity β : ℝ) * Real.log (M : ℝ) / (n : ℝ)) }
  have h0_mem : (0 : Fin M → ℝ) ∈ LambdaSet X s γ c₀ := by
    refine ⟨by simp [sparsity, support], fun δ hδ hcone => ?_⟩
    exfalso
    have hsup0 : support (0 : Fin M → ℝ) = ∅ := by ext j; simp [support]
    rw [hsup0] at hcone
    have h0 : restrictVec (∅ : Finset (Fin M)) δ = 0 := by ext j; simp [restrictVec]
    exact restrictVec_ne_zero_of_cone hδ hcone h0
  have hSne : S.Nonempty := ⟨_, 0, h0_mem, rfl⟩
  have hle_inf : empNormSq (X.mulVec (βL ω) - f) / (1 + ε) ≤ sInf S := by
    refine le_csInf hSne ?_
    rintro _ ⟨β, hβ, rfl⟩
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]
    have hpt := lasso_oracle_point hn (by omega) X f (fun i => W i ω) hr hε hγ hcol (hL ω) hω β hβ.2
    rw [lassoR_sq hn hM] at hpt
    have hnn : 0 ≤ (4 * (ε + 2) ^ 2 / ε) * ((fMax X) ^ 2 * (A ^ 2 * σ ^ 2 * (Real.log (M : ℝ) / (n : ℝ))) / γ ^ 2) *
        (sparsity β : ℝ) := by
      have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
      positivity
    have hrew : (empNormSq (X.mulVec β - f) +
          ((4 * (ε + 2) ^ 2 / ε) * (fMax X) ^ 2 * A ^ 2 * σ ^ 2 / γ ^ 2) *
            ((sparsity β : ℝ) * Real.log (M : ℝ) / (n : ℝ))) * (1 + ε) =
        (1 + ε) * empNormSq (X.mulVec β - f) +
          (1 + ε) * ((4 * (ε + 2) ^ 2 / ε) * ((fMax X) ^ 2 * (A ^ 2 * σ ^ 2 * (Real.log (M : ℝ) / (n : ℝ))) / γ ^ 2) *
            (sparsity β : ℝ)) := by ring
    rw [hrew]; nlinarith
  exact (div_le_iff₀' (by linarith : (0 : ℝ) < 1 + ε)).mp hle_inf

-- Proof of claim_6 (Proposition 6.3)
theorem prove_claim_6 : claim_6 := by
  intro ε hε
  let C : ℝ := 4 * (ε + 2) ^ 2 / ε
  refine ⟨C, by positivity, ?_⟩
  intro Ω _ μ _ n M s σ A C₀ X f W βD hn hM hs hsM hσ hA hC₀ hcol hW
  dsimp only
  intro hweak hs'1 hs'M hRE' hD
  have hA0 : 0 < A := by have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  have hr := lassoR_pos hn hM hA0 hσ
  have hfm : 0 < fMin X := fMin_pos_of_colNorm_pos (by omega) X hcol
  have hfm_le : fMin X ≤ fMax X := fMin_le_fMax (by omega) X
  let c₀ := (3 + 4 / ε) * fMax X / fMin X
  let κ := kappaRE X (s : ℝ) c₀
  let C₁ := 4 * ((1 + ε) * C₀ + C) * (phiMax X * (fMax X) ^ 2 / (κ ^ 2 * (fMin X) ^ 2))
  let s' := (s : ℝ) * max C₁ 1
  let κ₀ := kappaRE X s' c₀
  let C₂ := 16 * C₁ + C
  have hc₀_gt1 : 1 ≤ c₀ := by
    dsimp only [c₀]
    have h1 : 1 ≤ fMax X / fMin X := (one_le_div hfm).mpr hfm_le
    have h2 : 3 ≤ 3 + 4 / ε := by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hε]
    rw [mul_div_assoc]; nlinarith
  have hs_le_s' : (s : ℝ) ≤ s' := by
    dsimp only [s']; have h1 : 1 ≤ max C₁ 1 := le_max_right _ _
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; nlinarith
  have hκ₀_le_κ : κ₀ ≤ κ :=
    kappaRE_antitone X (by omega) (by exact_mod_cast hs) hs_le_s' (by linarith) le_rfl
  have hκ₀_pos : 0 < κ₀ := hRE'
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ₀_pos hκ₀_le_κ
  have hκ₀_le_κ1 : κ₀ ≤ kappaRE X s' 1 :=
    kappaRE_antitone X (by omega) hs'1 le_rfl (by norm_num) hc₀_gt1
  have hRE1 : AssumpRE X s' 1 := lt_of_lt_of_le hκ₀_pos hκ₀_le_κ1
  -- Construct a Lasso minimizer βL ω pointwise using exists_lassoSol
  have hexL : ∀ ω, ∃ βL : Fin M → ℝ, IsLassoSol X (f + fun i => W i ω) (lassoR n M A σ) βL :=
    fun ω => exists_lassoSol X (f + fun i => W i ω) hr hcol
  choose βL hL using hexL
  have hev := prob_eventA μ hn hM hσ hA0 X hcol hW
  refine hev.trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
  rcases hweak with ⟨βbar, hβbar_s, hβbar_bd⟩
  have hB1 := lemma_B1_det hn (by omega) X f (fun i => W i ω) hr hcol (hL ω) hω
  -- Step 1: Bound empNormSq (X βL - f) via βbar, then bound sparsity (βL ω) ≤ C₁ * s ≤ s'
  have hL_bar := lasso_oracle_point hn (by omega) X f (fun i => W i ω) hr hε hκ_pos hcol (hL ω) hω βbar
    (fun δ _ hcone => kappaRE_mul_le X (by exact_mod_cast hβbar_s) hcone)
  have hL_bar_le : empNormSq (X.mulVec (βL ω) - f) ≤
      ((1 + ε) * C₀ + C) * ((fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ ^ 2) * (sparsity βbar : ℝ) := by
    have hmul : (1 + ε) * empNormSq (X.mulVec βbar - f) ≤
        (1 + ε) * (C₀ * (fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ ^ 2 * (sparsity βbar : ℝ)) :=
      mul_le_mul_of_nonneg_left hβbar_bd (by linarith)
    have heq : (1 + ε) * (C₀ * (fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ ^ 2 * (sparsity βbar : ℝ)) +
          (4 * (ε + 2) ^ 2 / ε) * ((fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ ^ 2) * (sparsity βbar : ℝ) =
        ((1 + ε) * C₀ + C) * ((fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ ^ 2) * (sparsity βbar : ℝ) := by
      dsimp only [C]; ring
    linarith
  have hsp_L : (sparsity (βL ω) : ℝ) ≤ C₁ * (s : ℝ) := by
    have hsp1 := hB1.2.2
    have hdiv : empNormSq (X.mulVec (βL ω) - f) / (lassoR n M A σ) ^ 2 ≤
        ((1 + ε) * C₀ + C) * ((fMax X) ^ 2 / κ ^ 2) * (sparsity βbar : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos hr)]
      have heq : ((1 + ε) * C₀ + C) * ((fMax X) ^ 2 / κ ^ 2) * (sparsity βbar : ℝ) * (lassoR n M A σ) ^ 2 =
          ((1 + ε) * C₀ + C) * ((fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ ^ 2) * (sparsity βbar : ℝ) := by ring
      linarith
    have hmul : 4 * phiMax X / (fMin X) ^ 2 * (empNormSq (X.mulVec (βL ω) - f) / (lassoR n M A σ) ^ 2) ≤
        C₁ * (sparsity βbar : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hdiv (by have := phiMax_nonneg X; positivity : 0 ≤ 4 * phiMax X / (fMin X) ^ 2)
      have heq : 4 * phiMax X / (fMin X) ^ 2 * (((1 + ε) * C₀ + C) * ((fMax X) ^ 2 / κ ^ 2) * (sparsity βbar : ℝ)) =
          C₁ * (sparsity βbar : ℝ) := by dsimp only [C₁]; ring
      rw [heq] at h1; exact h1
    have hC₁0 : 0 ≤ C₁ := by
      dsimp only [C₁, C]; have := phiMax_nonneg X; positivity
    have hbar_s : C₁ * (sparsity βbar : ℝ) ≤ C₁ * (s : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hβbar_s) hC₁0
    linarith
  have hsp_L_s' : (sparsity (βL ω) : ℝ) ≤ s' := by
    dsimp only [s']; have := le_max_left C₁ 1
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; nlinarith
  -- Step 2: Apply Theorem 5.1 (thm51_det) at s'
  have h51 := thm51_det hn (by omega) X f (fun i => W i ω) hr hcol hRE1 (hL ω) (hD ω) hω hsp_L_s'
  have hD_le_L : empNormSq (X.mulVec (βD ω) - f) ≤
      empNormSq (X.mulVec (βL ω) - f) +
        16 * C₁ * ((fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ₀ ^ 2) * (s : ℝ) := by
    have h1 := (abs_le.mp h51).2
    have hκinv : 1 / (kappaRE X s' 1) ^ 2 ≤ 1 / κ₀ ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hκ₀_pos) (pow_le_pow_left₀ (le_of_lt hκ₀_pos) hκ₀_le_κ1 2)
    have hsp_mul : 16 * (lassoR n M A σ) ^ 2 * (sparsity (βL ω) : ℝ) * (fMax X) ^ 2 / (kappaRE X s' 1) ^ 2 ≤
        16 * C₁ * ((fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ₀ ^ 2) * (s : ℝ) := by
      have hfm0 : 0 ≤ (fMax X) ^ 2 := sq_nonneg _
      have hr20 : 0 ≤ (lassoR n M A σ) ^ 2 := sq_nonneg _
      have hstep1 : 16 * (lassoR n M A σ) ^ 2 * (sparsity (βL ω) : ℝ) * (fMax X) ^ 2 / (kappaRE X s' 1) ^ 2 ≤
          16 * (lassoR n M A σ) ^ 2 * (C₁ * (s : ℝ)) * (fMax X) ^ 2 / (kappaRE X s' 1) ^ 2 := by
        have hnum : (16 * (lassoR n M A σ) ^ 2 * (fMax X) ^ 2) * (sparsity (βL ω) : ℝ) ≤
            (16 * (lassoR n M A σ) ^ 2 * (fMax X) ^ 2) * (C₁ * (s : ℝ)) :=
          mul_le_mul_of_nonneg_left hsp_L (by positivity)
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      have hC₁0 : 0 ≤ C₁ := by dsimp only [C₁, C]; have := phiMax_nonneg X; positivity
      have hstep2 : (16 * (lassoR n M A σ) ^ 2 * (C₁ * (s : ℝ)) * (fMax X) ^ 2) * (1 / (kappaRE X s' 1) ^ 2) ≤
          (16 * (lassoR n M A σ) ^ 2 * (C₁ * (s : ℝ)) * (fMax X) ^ 2) * (1 / κ₀ ^ 2) :=
        mul_le_mul_of_nonneg_left hκinv (by positivity)
      have heq1 : 16 * (lassoR n M A σ) ^ 2 * (C₁ * (s : ℝ)) * (fMax X) ^ 2 / (kappaRE X s' 1) ^ 2 =
          (16 * (lassoR n M A σ) ^ 2 * (C₁ * (s : ℝ)) * (fMax X) ^ 2) * (1 / (kappaRE X s' 1) ^ 2) := by ring
      have heq2 : (16 * (lassoR n M A σ) ^ 2 * (C₁ * (s : ℝ)) * (fMax X) ^ 2) * (1 / κ₀ ^ 2) =
          16 * C₁ * ((fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ₀ ^ 2) * (s : ℝ) := by ring
      linarith
    linarith
  -- Step 3: Bound empNormSq (X βL - f) by inf_{sparsity β = s}
  let S : Set ℝ := { t : ℝ | ∃ β : Fin M → ℝ, sparsity β = s ∧ t = empNormSq (X.mulVec β - f) }
  have hSne : S.Nonempty := by
    classical
    let β₀ : Fin M → ℝ := fun j => if j.val < s then 1 else 0
    have hsp0 : sparsity β₀ = s := by
      have hsup : support β₀ = Finset.univ.filter (fun j : Fin M => j.val < s) := by
        ext j; simp only [support, β₀, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h <;> simp [h]
      unfold sparsity; rw [hsup]
      have himg : Finset.univ.filter (fun j : Fin M => j.val < s) =
          (Finset.univ : Finset (Fin s)).image (Fin.castLE hsM) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hj => ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
      rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hsM), Finset.card_univ, Fintype.card_fin]
    exact ⟨_, β₀, hsp0, rfl⟩
  have hL_le_inf : empNormSq (X.mulVec (βL ω) - f) ≤
      (1 + ε) * sInf S + C * ((fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ₀ ^ 2) * (s : ℝ) := by
    have hle : (empNormSq (X.mulVec (βL ω) - f) -
          C * ((fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ₀ ^ 2) * (s : ℝ)) / (1 + ε) ≤ sInf S := by
      refine le_csInf hSne ?_
      rintro _ ⟨β, hβs, rfl⟩
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]
      have hpt := lasso_oracle_point hn (by omega) X f (fun i => W i ω) hr hε hκ_pos hcol (hL ω) hω β
        (fun δ _ hcone => kappaRE_mul_le X (by exact_mod_cast (le_of_eq hβs)) hcone)
      rw [hβs] at hpt
      have hκinv : 1 / κ ^ 2 ≤ 1 / κ₀ ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hκ₀_pos) (pow_le_pow_left₀ (le_of_lt hκ₀_pos) hκ₀_le_κ 2)
      have hmono : C * ((fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ ^ 2) * (s : ℝ) ≤
          C * ((fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ₀ ^ 2) * (s : ℝ) := by
        have h1 : (C * (fMax X) ^ 2 * (lassoR n M A σ) ^ 2 * (s : ℝ)) * (1 / κ ^ 2) ≤
            (C * (fMax X) ^ 2 * (lassoR n M A σ) ^ 2 * (s : ℝ)) * (1 / κ₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hκinv (by dsimp only [C]; positivity)
        have he1 : C * ((fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ ^ 2) * (s : ℝ) =
            (C * (fMax X) ^ 2 * (lassoR n M A σ) ^ 2 * (s : ℝ)) * (1 / κ ^ 2) := by ring
        have he2 : C * ((fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ₀ ^ 2) * (s : ℝ) =
            (C * (fMax X) ^ 2 * (lassoR n M A σ) ^ 2 * (s : ℝ)) * (1 / κ₀ ^ 2) := by ring
        linarith
      dsimp only [C] at *; linarith
    have := (div_le_iff₀' (by linarith : (0 : ℝ) < 1 + ε)).mp hle
    linarith
  have hr2 := lassoR_sq (A := A) (σ := σ) hn hM
  have heq : 16 * C₁ * ((fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ₀ ^ 2) * (s : ℝ) +
      C * ((fMax X) ^ 2 * (lassoR n M A σ) ^ 2 / κ₀ ^ 2) * (s : ℝ) =
      C₂ * ((fMax X) ^ 2 * A ^ 2 * σ ^ 2 / κ₀ ^ 2) * ((s : ℝ) * Real.log (M : ℝ) / (n : ℝ)) := by
    rw [hr2]; dsimp only [C₂]; ring
  change empNormSq (X.mulVec (βD ω) - f) ≤
    (1 + ε) * sInf S + C₂ * ((fMax X) ^ 2 * A ^ 2 * σ ^ 2 / κ₀ ^ 2) * ((s : ℝ) * Real.log (M : ℝ) / (n : ℝ))
  linarith

-- Shared parametric ℓ₁ / prediction / ℓ_p deterministic engine for Theorems 7.1, 7.2, and 7.3!
private lemma parametric_bounds_det {n M s : ℕ} {c₀ r : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hs : 1 ≤ s) (hc₀ : 0 < c₀) (hr : 0 < r)
    (X : Matrix (Fin n) (Fin M) ℝ) (δ : Fin M → ℝ) (J₀ : Finset (Fin M))
    (hJ₀ : J₀.card ≤ s) (hRE : AssumpRE X (s : ℝ) c₀)
    (hcone : l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * l1Norm (restrictVec J₀ δ))
    (hquad_bd : empNormSq (X.mulVec δ) ≤ 4 * r * Real.sqrt (s : ℝ) * l2Norm (restrictVec J₀ δ)) :
    l1Norm δ ≤ (1 + c₀) * 4 * r * (s : ℝ) / (kappaRE X (s : ℝ) c₀) ^ 2 ∧
    l2NormSq (X.mulVec δ) ≤ 16 * r ^ 2 * (s : ℝ) * (n : ℝ) / (kappaRE X (s : ℝ) c₀) ^ 2 ∧
    (∀ m : ℕ, s ≤ m → s + m ≤ M → AssumpREm X s m c₀ →
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        lpNormPow p δ ≤
          ((1 + c₀) * 4) ^ (2 - p) * (16 : ℝ) ^ (p - 1) *
            (1 + c₀ * Real.sqrt ((s : ℝ) / (m : ℝ))) ^ (2 * (p - 1)) * (s : ℝ) *
            (r / (kappaREm X s m c₀) ^ 2) ^ p) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let κ := kappaRE X (s : ℝ) c₀
  have hκ : 0 < κ := hRE
  have hre : κ * l2Norm (restrictVec J₀ δ) ≤ empNorm (X.mulVec δ) :=
    kappaRE_mul_le X (by exact_mod_cast hJ₀) hcone
  have hre2 : κ ^ 2 * (l2Norm (restrictVec J₀ δ)) ^ 2 ≤ empNormSq (X.mulVec δ) := by
    rw [← empNorm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (le_of_lt hκ) (l2Norm_nonneg _)) hre 2
  have hl2_J₀ : l2Norm (restrictVec J₀ δ) ≤ 4 * r * Real.sqrt (s : ℝ) / κ ^ 2 := by
    have h1 : κ ^ 2 * (l2Norm (restrictVec J₀ δ)) ^ 2 ≤ 4 * r * Real.sqrt (s : ℝ) * l2Norm (restrictVec J₀ δ) :=
      hre2.trans hquad_bd
    rw [le_div_iff₀ (sq_pos_of_pos hκ)]
    by_cases h0 : l2Norm (restrictVec J₀ δ) = 0
    · rw [h0, zero_mul]; positivity
    · have hpos : 0 < l2Norm (restrictVec J₀ δ) := lt_of_le_of_ne (l2Norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hl1_bd : l1Norm δ ≤ (1 + c₀) * 4 * r * (s : ℝ) / κ ^ 2 := by
    have h1 : l1Norm δ ≤ (1 + c₀) * l1Norm (restrictVec J₀ δ) := by
      have := l1Norm_restrict_add_compl J₀ δ; linarith
    have h2 : l1Norm (restrictVec J₀ δ) ≤ Real.sqrt (s : ℝ) * l2Norm (restrictVec J₀ δ) :=
      (l1Norm_restrict_le_sqrt_card_mul_l2 J₀ δ).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hJ₀)) (l2Norm_nonneg _))
    have h3 : Real.sqrt (s : ℝ) * l2Norm (restrictVec J₀ δ) ≤ 4 * r * (s : ℝ) / κ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hl2_J₀ (Real.sqrt_nonneg (s : ℝ))
      have hsq : Real.sqrt (s : ℝ) * (4 * r * Real.sqrt (s : ℝ) / κ ^ 2) = 4 * r * (s : ℝ) / κ ^ 2 := by
        have hss : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg s)
        calc _ = 4 * r * (Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ)) / κ ^ 2 := by ring
          _ = _ := by rw [hss]
      linarith
    have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (by linarith : 0 ≤ 1 + c₀)
    linarith [show (1 + c₀) * (4 * r * (s : ℝ) / κ ^ 2) = (1 + c₀) * 4 * r * (s : ℝ) / κ ^ 2 by ring]
  have hpred_bd : l2NormSq (X.mulVec δ) ≤ 16 * r ^ 2 * (s : ℝ) * (n : ℝ) / κ ^ 2 := by
    have h1 : empNormSq (X.mulVec δ) ≤ 16 * r ^ 2 * (s : ℝ) / κ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hl2_J₀ (by positivity : 0 ≤ 4 * r * Real.sqrt (s : ℝ))
      have heq : 4 * r * Real.sqrt (s : ℝ) * (4 * r * Real.sqrt (s : ℝ) / κ ^ 2) = 16 * r ^ 2 * (s : ℝ) / κ ^ 2 := by
        have hss : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg s)
        calc _ = 16 * r ^ 2 * (Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ)) / κ ^ 2 := by ring
          _ = _ := by rw [hss]
      linarith
    rw [empNormSq_eq_l2NormSq_div, div_le_iff₀ hn0] at h1
    linarith [show 16 * r ^ 2 * (s : ℝ) / κ ^ 2 * (n : ℝ) = 16 * r ^ 2 * (s : ℝ) * (n : ℝ) / κ ^ 2 by ring]
  refine ⟨hl1_bd, hpred_bd, fun m hsm hsmM hREm p hp1 hp2 => ?_⟩
  let κm := kappaREm X s m c₀
  have hκm : 0 < κm := hREm
  have hκm_le_κ : κm ≤ κ := kappaREm_le_kappaRE X hM hs (le_of_lt hc₀)
  rcases exists_topOutside J₀ m δ with ⟨J₁, htop⟩
  let J₀₁ := J₀ ∪ J₁
  have hrem := kappaREm_mul_le X hJ₀ htop hcone
  have hrem2 : κm ^ 2 * (l2Norm (restrictVec J₀₁ δ)) ^ 2 ≤ empNormSq (X.mulVec δ) := by
    rw [← empNorm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (le_of_lt hκm) (l2Norm_nonneg _)) hrem 2
  have hquad01 : empNormSq (X.mulVec δ) ≤ 4 * r * Real.sqrt (s : ℝ) * l2Norm (restrictVec J₀₁ δ) :=
    hquad_bd.trans (mul_le_mul_of_nonneg_left (l2Norm_restrict_mono Finset.subset_union_left δ) (by positivity))
  have hl2_01 : l2Norm (restrictVec J₀₁ δ) ≤ 4 * r * Real.sqrt (s : ℝ) / κm ^ 2 := by
    have h1 := hrem2.trans hquad01
    rw [le_div_iff₀ (sq_pos_of_pos hκm)]
    by_cases h0 : l2Norm (restrictVec J₀₁ δ) = 0
    · rw [h0, zero_mul]; positivity
    · have hpos : 0 < l2Norm (restrictVec J₀₁ δ) := lt_of_le_of_ne (l2Norm_nonneg _) (Ne.symm h0)
      nlinarith
  have htail := l2Norm_tail_le_l1_div_sqrt (by omega : 1 ≤ m) hsmM hJ₀ δ htop
  have htail_le : l2Norm (restrictVec J₀₁ᶜ δ) ≤ c₀ * Real.sqrt ((s : ℝ) / (m : ℝ)) * l2Norm (restrictVec J₀₁ δ) := by
    have hc1 : l1Norm (restrictVec J₀ δ) ≤ Real.sqrt (s : ℝ) * l2Norm (restrictVec J₀ δ) :=
      (l1Norm_restrict_le_sqrt_card_mul_l2 J₀ δ).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hJ₀)) (l2Norm_nonneg _))
    have hc2 : l2Norm (restrictVec J₀ δ) ≤ l2Norm (restrictVec J₀₁ δ) :=
      l2Norm_restrict_mono Finset.subset_union_left δ
    have hc3 : l1Norm (restrictVec J₀ᶜ δ) ≤ c₀ * Real.sqrt (s : ℝ) * l2Norm (restrictVec J₀₁ δ) := by
      have := mul_le_mul_of_nonneg_left (hc1.trans (mul_le_mul_of_nonneg_left hc2 (Real.sqrt_nonneg _))) (le_of_lt hc₀)
      linarith
    calc l2Norm (restrictVec J₀₁ᶜ δ) ≤ l1Norm (restrictVec J₀ᶜ δ) / Real.sqrt (m : ℝ) := htail
      _ ≤ (c₀ * Real.sqrt (s : ℝ) * l2Norm (restrictVec J₀₁ δ)) / Real.sqrt (m : ℝ) :=
          div_le_div_of_nonneg_right hc3 (Real.sqrt_nonneg _)
      _ = c₀ * (Real.sqrt (s : ℝ) / Real.sqrt (m : ℝ)) * l2Norm (restrictVec J₀₁ δ) := by ring
      _ = c₀ * Real.sqrt ((s : ℝ) / (m : ℝ)) * l2Norm (restrictVec J₀₁ δ) := by
          rw [Real.sqrt_div (Nat.cast_nonneg s)]
  have hl2_all : l2Norm δ ≤ (1 + c₀ * Real.sqrt ((s : ℝ) / (m : ℝ))) * (4 * r * Real.sqrt (s : ℝ) / κm ^ 2) := by
    have hadd := l2Norm_add_compl_le J₀₁ δ
    have h1 : l2Norm δ ≤ (1 + c₀ * Real.sqrt ((s : ℝ) / (m : ℝ))) * l2Norm (restrictVec J₀₁ δ) := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hl2_01 (by positivity))
  have hl2_sq_bd : l2NormSq δ ≤
      16 * (1 + c₀ * Real.sqrt ((s : ℝ) / (m : ℝ))) ^ 2 * (s : ℝ) * (r / κm ^ 2) ^ 2 := by
    rw [← l2Norm_sq]
    have hsq := pow_le_pow_left₀ (l2Norm_nonneg δ) hl2_all 2
    have heq : ((1 + c₀ * Real.sqrt ((s : ℝ) / (m : ℝ))) * (4 * r * Real.sqrt (s : ℝ) / κm ^ 2)) ^ 2 =
        16 * (1 + c₀ * Real.sqrt ((s : ℝ) / (m : ℝ))) ^ 2 * (s : ℝ) * (r / κm ^ 2) ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)]; ring
    linarith
  have hl1_km : l1Norm δ ≤ ((1 + c₀) * 4) * (s : ℝ) * (r / κm ^ 2) := by
    have hinv : 1 / κ ^ 2 ≤ 1 / κm ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hκm) (pow_le_pow_left₀ (le_of_lt hκm) hκm_le_κ 2)
    have hmul : ((1 + c₀) * 4 * r * (s : ℝ)) * (1 / κ ^ 2) ≤ ((1 + c₀) * 4 * r * (s : ℝ)) * (1 / κm ^ 2) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    have he1 : (1 + c₀) * 4 * r * (s : ℝ) / κ ^ 2 = ((1 + c₀) * 4 * r * (s : ℝ)) * (1 / κ ^ 2) := by ring
    have he2 : ((1 + c₀) * 4 * r * (s : ℝ)) * (1 / κm ^ 2) = ((1 + c₀) * 4) * (s : ℝ) * (r / κm ^ 2) := by ring
    linarith
  have hinterp := holder_lp_interp (fun j => |δ j|) (fun _ => abs_nonneg _)
    (by simpa only [l1Norm] using hl1_km)
    (by simpa only [l2NormSq, sq_abs] using hl2_sq_bd) hp1 hp2
  -- Simplify b₁^(2-p) * b₂^(p-1)
  let t : ℝ := r / κm ^ 2
  let u : ℝ := 1 + c₀ * Real.sqrt ((s : ℝ) / (m : ℝ))
  have ht0 : 0 ≤ t := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hc40 : 0 ≤ (1 + c₀) * 4 := by positivity
  have h160 : (0 : ℝ) ≤ 16 := by norm_num
  have hsimp : (((1 + c₀) * 4) * (s : ℝ) * t) ^ (2 - p) * (16 * u ^ 2 * (s : ℝ) * t ^ 2) ^ (p - 1) =
      ((1 + c₀) * 4) ^ (2 - p) * (16 : ℝ) ^ (p - 1) * u ^ (2 * (p - 1)) * (s : ℝ) * t ^ p := by
    rw [Real.mul_rpow (mul_nonneg hc40 hs0) ht0, Real.mul_rpow hc40 hs0,
        Real.mul_rpow (mul_nonneg (mul_nonneg h160 (sq_nonneg u)) hs0) (sq_nonneg t),
        Real.mul_rpow (mul_nonneg h160 (sq_nonneg u)) hs0,
        Real.mul_rpow h160 (sq_nonneg u),
        ← Real.rpow_natCast u 2, ← Real.rpow_mul hu0,
        ← Real.rpow_natCast t 2, ← Real.rpow_mul ht0]
    have hs_exp : (s : ℝ) ^ (2 - p) * (s : ℝ) ^ (p - 1) = (s : ℝ) := by
      rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < s) : (0 : ℝ) < (s : ℝ))]
      norm_num
    have ht_exp : t ^ (2 - p) * t ^ ((2 : ℕ) * (p - 1)) = t ^ p := by
      rw [← Real.rpow_add (by dsimp only [t]; positivity : 0 < t)]
      congr 1; norm_num; ring
    have hu_exp : u ^ ((2 : ℕ) * (p - 1)) = u ^ (2 * (p - 1)) := by norm_num
    rw [hu_exp]
    calc _ = ((1 + c₀) * 4) ^ (2 - p) * (16 : ℝ) ^ (p - 1) * u ^ (2 * (p - 1)) *
            ((s : ℝ) ^ (2 - p) * (s : ℝ) ^ (p - 1)) * (t ^ (2 - p) * t ^ ((2 : ℕ) * (p - 1))) := by ring
      _ = _ := by rw [hs_exp, ht_exp]
  change lpNormPow p δ ≤ _
  unfold lpNormPow
  exact hinterp.trans (le_of_eq hsimp)

-- Deterministic Dantzig parametric engine (shared by Theorem 7.1 and Theorem 7.3!)
private lemma dantzig_parametric_det {n M s : ℕ} {r : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hs : 1 ≤ s) (hr : 0 < r)
    (X : Matrix (Fin n) (Fin M) ℝ) (y : Fin n → ℝ)
    (hcol1 : ∀ j : Fin M, colNorm X j = 1) (hRE : AssumpRE X (s : ℝ) 1)
    {β βD : Fin M → ℝ} (hβs : sparsity β ≤ s) (hβD : InDantzigSet X y r β) (hD : IsDantzigSol X y r βD) :
    l1Norm (βD - β) ≤ 8 * r * (s : ℝ) / (kappaRE X (s : ℝ) 1) ^ 2 ∧
    l2NormSq (X.mulVec (βD - β)) ≤ 16 * r ^ 2 * (s : ℝ) * (n : ℝ) / (kappaRE X (s : ℝ) 1) ^ 2 ∧
    (∀ m : ℕ, s ≤ m → s + m ≤ M → AssumpREm X s m 1 →
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        lpNormPow p (βD - β) ≤
          (2 : ℝ) ^ (p - 1) * 8 * (1 + Real.sqrt ((s : ℝ) / (m : ℝ))) ^ (2 * (p - 1)) * (s : ℝ) *
            (r / (kappaREm X s m 1) ^ 2) ^ p) := by
  let δ := βD - β
  let J₀ := support β
  have hcone : l1Norm (restrictVec J₀ᶜ δ) ≤ 1 * l1Norm (restrictVec J₀ δ) := by
    rw [one_mul]; exact dantzig_cone hβD hD
  have hinf : linfNorm (fun j => dotProduct (fun i => X i j) (X.mulVec δ) / (n : ℝ)) ≤ 2 * r := by
    rw [linfNorm_le_iff (by positivity)]
    intro j
    have h1 := hβD j; have h2 := hD.1 j
    rw [hcol1 j, mul_one] at h1 h2
    have hsplit : dotProduct (fun i => X i j) (X.mulVec δ) / (n : ℝ) =
        dotProduct (fun i => X i j) (y - X.mulVec β) / (n : ℝ) -
        dotProduct (fun i => X i j) (y - X.mulVec βD) / (n : ℝ) := by
      have : X.mulVec δ = (y - X.mulVec β) - (y - X.mulVec βD) := by
        rw [Matrix.mulVec_sub]; ext i; simp [δ]
      rw [this, dotProduct_sub, sub_div]
    rw [hsplit]
    exact (abs_sub _ _).trans (by linarith)
  have hquad_bd : empNormSq (X.mulVec δ) ≤ 4 * r * Real.sqrt (s : ℝ) * l2Norm (restrictVec J₀ δ) := by
    have hdot : empNormSq (X.mulVec δ) =
        dotProduct (fun j => dotProduct (fun i => X i j) (X.mulVec δ) / (n : ℝ)) δ := by
      unfold empNormSq
      have hss : ∑ i : Fin n, (X.mulVec δ i) ^ 2 = dotProduct (X.mulVec δ) (X.mulVec δ) :=
        Finset.sum_congr rfl fun i _ => sq _
      rw [hss, dotProduct_mulVec_comm, Finset.sum_div]
      unfold dotProduct; refine Finset.sum_congr rfl fun j _ => by ring
    have h1 : empNormSq (X.mulVec δ) ≤ 2 * r * l1Norm δ := by
      rw [hdot]
      exact ((le_abs_self _).trans (abs_dotProduct_le_linf_mul_l1 _ δ)).trans
        (mul_le_mul_of_nonneg_right hinf (l1Norm_nonneg δ))
    have h2 : l1Norm δ ≤ 2 * l1Norm (restrictVec J₀ δ) := by
      have := l1Norm_restrict_add_compl J₀ δ; linarith
    have h3 : l1Norm (restrictVec J₀ δ) ≤ Real.sqrt (s : ℝ) * l2Norm (restrictVec J₀ δ) :=
      (l1Norm_restrict_le_sqrt_card_mul_l2 J₀ δ).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hβs)) (l2Norm_nonneg _))
    nlinarith
  have hpar := parametric_bounds_det hn hM hs one_pos hr X δ J₀ hβs hRE hcone hquad_bd
  refine ⟨by linarith [hpar.1], hpar.2.1, fun m hsm hsmM hREm p hp1 hp2 => ?_⟩
  have hp := hpar.2.2 m hsm hsmM hREm p hp1 hp2
  have hconst : ((1 + (1 : ℝ)) * 4) ^ (2 - p) * (16 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (p - 1) * 8 := by
    have h8 : (1 + (1 : ℝ)) * 4 = 8 := by norm_num
    have h16 : (16 : ℝ) = 2 * 8 := by norm_num
    rw [h8, h16, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 8)]
    calc (8 : ℝ) ^ (2 - p) * ((2 : ℝ) ^ (p - 1) * (8 : ℝ) ^ (p - 1))
        = (2 : ℝ) ^ (p - 1) * ((8 : ℝ) ^ (2 - p) * (8 : ℝ) ^ (p - 1)) := by ring
      _ = (2 : ℝ) ^ (p - 1) * (8 : ℝ) ^ ((2 - p) + (p - 1)) := by rw [← Real.rpow_add (by norm_num)]
      _ = (2 : ℝ) ^ (p - 1) * 8 := by norm_num
  rw [hconst, one_mul] at hp; exact hp

-- Proof of claim_7 (Theorem 7.1)
theorem prove_claim_7 : claim_7 := by
  intro Ω _ μ _ n M s σ A X βstar W βD hn hM hs hsM hσ hA hcol1 hβs hW hRE hD
  have hA0 : 0 < A := by have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  have hr := lassoR_pos hn hM hA0 hσ
  have hcol : ∀ j : Fin M, 0 < colNorm X j := fun j => by rw [hcol1 j]; norm_num
  have hev := prob_eventB μ hn hM hσ hA0 X hcol hW
  refine hev.trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
  have hβstar_in : InDantzigSet X (X.mulVec βstar + fun i => W i ω) (lassoR n M A σ) βstar := fun j => by
    have hsub : (X.mulVec βstar + fun i => W i ω) - X.mulVec βstar = fun i => W i ω := by ext i; simp
    rw [hsub, hcol1 j, mul_one]; have := hω j; rw [hcol1 j, mul_one] at this; exact this
  have hpar := dantzig_parametric_det hn (by omega) hs hr X (X.mulVec βstar + fun i => W i ω)
    hcol1 hRE hβs hβstar_in (hD ω)
  have hr2 := lassoR_sq (A := A) (σ := σ) hn hM
  refine ⟨?_, ?_, fun m hsm hsmM hREm p hp1 hp2 => ?_⟩
  · have h1 := hpar.1; unfold lassoR at h1; linarith [show 8 * (A * σ * Real.sqrt (Real.log (M : ℝ) / (n : ℝ))) * (s : ℝ) / (kappaRE X (s : ℝ) 1) ^ 2 = (8 * A / (kappaRE X (s : ℝ) 1) ^ 2) * σ * (s : ℝ) * Real.sqrt (Real.log (M : ℝ) / (n : ℝ)) by ring]
  · have h2 := hpar.2.1; rw [hr2] at h2
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have heq : 16 * (A ^ 2 * σ ^ 2 * (Real.log (M : ℝ) / (n : ℝ))) * (s : ℝ) * (n : ℝ) / (kappaRE X (s : ℝ) 1) ^ 2 =
        (16 * A ^ 2 / (kappaRE X (s : ℝ) 1) ^ 2) * σ ^ 2 * (s : ℝ) * Real.log (M : ℝ) := by
      field_simp
    linarith
  · have h3 := hpar.2.2 m hsm hsmM hREm p hp1 hp2
    have heq : lassoR n M A σ / (kappaREm X s m 1) ^ 2 =
        A * σ / (kappaREm X s m 1) ^ 2 * Real.sqrt (Real.log (M : ℝ) / (n : ℝ)) := by
      unfold lassoR; ring
    rw [heq] at h3; exact h3

-- Proof of claim_8 (Theorem 7.2)
theorem prove_claim_8 : claim_8 := by
  intro Ω _ μ _ n M s σ A X βstar W βL hn hM hs hsM hσ hA hcol1 hβs hW hRE hL
  have hA0 : 0 < A := by have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  have hr := lassoR_pos hn hM hA0 hσ
  have hcol : ∀ j : Fin M, 0 < colNorm X j := fun j => by rw [hcol1 j]; norm_num
  have hfm : fMin X = 1 := fMin_eq_one_of_unit (by omega) X hcol1
  have hev := prob_eventA μ hn hM hσ hA0 X hcol hW
  refine hev.trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
  have hB1 := lemma_B1_det hn (by omega) X (X.mulVec βstar) (fun i => W i ω) hr hcol (hL ω) hω
  let δ := βL ω - βstar
  let J₀ := support βstar
  have hB1_star := hB1.1 βstar
  have hzero : empNormSq (X.mulVec βstar - X.mulVec βstar) = 0 := by simp [empNormSq]
  have h1 := hB1_star.1
  have h2 := hB1_star.2
  rw [hzero, zero_add] at h1 h2
  simp only [hcol1, one_mul, one_pow] at h1 h2
  have hcone : l1Norm (restrictVec J₀ᶜ δ) ≤ 3 * l1Norm (restrictVec J₀ δ) := by
    have hnn := empNormSq_nonneg (X.mulVec (βL ω) - X.mulVec βstar)
    have hsum : l1Norm δ ≤ 4 * l1Norm (restrictVec J₀ δ) := by
      rw [l1Norm_restrict_eq_sum]; unfold l1Norm; simp only [δ, Pi.sub_apply]; nlinarith
    have hsplit := l1Norm_restrict_add_compl J₀ δ; linarith
  have hquad_bd : empNormSq (X.mulVec δ) ≤ 4 * lassoR n M A σ * Real.sqrt (s : ℝ) * l2Norm (restrictVec J₀ δ) := by
    have hmv : X.mulVec δ = X.mulVec (βL ω) - X.mulVec βstar := Matrix.mulVec_sub X (βL ω) βstar
    rw [hmv]
    have hnn : 0 ≤ lassoR n M A σ * ∑ j : Fin M, |βL ω j - βstar j| :=
      mul_nonneg (le_of_lt hr) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hle : empNormSq (X.mulVec (βL ω) - X.mulVec βstar) ≤
        4 * lassoR n M A σ * Real.sqrt (sparsity βstar : ℝ) *
          Real.sqrt (∑ j ∈ J₀, |βL ω j - βstar j| ^ 2) := by linarith
    have hl2 : Real.sqrt (∑ j ∈ J₀, |βL ω j - βstar j| ^ 2) = l2Norm (restrictVec J₀ δ) := by
      unfold l2Norm; rw [l2NormSq_restrict_eq_sum]; congr 1
      refine Finset.sum_congr rfl fun j _ => by simp [δ, sq_abs]
    rw [hl2] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hβs)) (by positivity))
      (l2Norm_nonneg _))
  have hpar := parametric_bounds_det hn (by omega) hs (by norm_num : (0 : ℝ) < 3) hr X δ J₀ hβs hRE hcone hquad_bd
  have hr2 := lassoR_sq (A := A) (σ := σ) hn hM
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpred : l2NormSq (X.mulVec δ) ≤ (16 * A ^ 2 / (kappaRE X (s : ℝ) 3) ^ 2) * σ ^ 2 * (s : ℝ) * Real.log (M : ℝ) := by
    have h2' := hpar.2.1; rw [hr2] at h2'
    have heq : 16 * (A ^ 2 * σ ^ 2 * (Real.log (M : ℝ) / (n : ℝ))) * (s : ℝ) * (n : ℝ) / (kappaRE X (s : ℝ) 3) ^ 2 =
        (16 * A ^ 2 / (kappaRE X (s : ℝ) 3) ^ 2) * σ ^ 2 * (s : ℝ) * Real.log (M : ℝ) := by
      field_simp
    linarith
  refine ⟨?_, hpred, ?_, fun m hsm hsmM hREm p hp1 hp2 => ?_⟩
  · have h1' := hpar.1; unfold lassoR at h1'
    have heq : (1 + (3 : ℝ)) * 4 * (A * σ * Real.sqrt (Real.log (M : ℝ) / (n : ℝ))) * (s : ℝ) / (kappaRE X (s : ℝ) 3) ^ 2 =
        (16 * A / (kappaRE X (s : ℝ) 3) ^ 2) * σ * (s : ℝ) * Real.sqrt (Real.log (M : ℝ) / (n : ℝ)) := by ring
    linarith
  · have hsp := hB1.2.2; rw [hfm, one_pow, div_one] at hsp
    have hemp : empNormSq (X.mulVec (βL ω) - X.mulVec βstar) / (lassoR n M A σ) ^ 2 ≤
        16 * (s : ℝ) / (kappaRE X (s : ℝ) 3) ^ 2 := by
      rw [← Matrix.mulVec_sub, empNormSq_eq_l2NormSq_div, div_le_iff₀ (sq_pos_of_pos hr)]
      have h2' := hpar.2.1
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < (n : ℝ))]
      linarith [show 16 * (s : ℝ) / (kappaRE X (s : ℝ) 3) ^ 2 * (lassoR n M A σ) ^ 2 * (n : ℝ) =
        16 * (lassoR n M A σ) ^ 2 * (s : ℝ) * (n : ℝ) / (kappaRE X (s : ℝ) 3) ^ 2 by ring]
    have hmul := mul_le_mul_of_nonneg_left hemp (by have := phiMax_nonneg X; positivity : 0 ≤ 4 * phiMax X)
    linarith [show 4 * phiMax X * (16 * (s : ℝ) / (kappaRE X (s : ℝ) 3) ^ 2) =
      (64 * phiMax X / (kappaRE X (s : ℝ) 3) ^ 2) * (s : ℝ) by ring]
  · have h3 := hpar.2.2 m hsm hsmM hREm p hp1 hp2
    have hconst : ((1 + (3 : ℝ)) * 4) ^ (2 - p) * (16 : ℝ) ^ (p - 1) = 16 := by
      have h16 : (1 + (3 : ℝ)) * 4 = 16 := by norm_num
      rw [h16, ← Real.rpow_add (by norm_num : (0 : ℝ) < 16)]; norm_num
    have heq : lassoR n M A σ / (kappaREm X s m 3) ^ 2 =
        A * σ / (kappaREm X s m 3) ^ 2 * Real.sqrt (Real.log (M : ℝ) / (n : ℝ)) := by
      unfold lassoR; ring
    rw [hconst, heq] at h3; exact h3

-- Proof of claim_9 (Theorem 7.3)
theorem prove_claim_9 : claim_9 := by
  intro Ω _ μ _ n M s σ A X βstar W βD hn hM hs hsM hσ hA hcol1 hβs hW hRE hD
  have hA0 : 0 < A := by have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith
  have hr := lassoR_pos hn hM hA0 hσ
  have hcol : ∀ j : Fin M, 0 < colNorm X j := fun j => by rw [hcol1 j]; norm_num
  have hev := prob_eventB μ hn hM hσ hA0 X hcol hW
  refine hev.trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
  dsimp only
  let y := X.mulVec βstar + fun i => W i ω
  let r := lassoR n M A σ
  have hβstar_in : InDantzigSet X y r βstar := fun j => by
    have hsub : y - X.mulVec βstar = fun i => W i ω := by ext i; simp [y]
    rw [hsub, hcol1 j, mul_one]; have := hω j; rw [hcol1 j, mul_one] at this; exact this
  have hr2 := lassoR_sq (A := A) (σ := σ) hn hM
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  refine ⟨?_, ?_, fun m hsm hsmM hREm p hp1 hp2 => ?_⟩
  · refine csSup_le ⟨_, βstar, hβstar_in, hβs, rfl⟩ ?_
    rintro _ ⟨β, hβin, hβsp, rfl⟩
    have h1 := (dantzig_parametric_det hn (by omega) hs hr X y hcol1 hRE hβsp hβin (hD ω)).1
    unfold lassoR at h1
    linarith [show 8 * (A * σ * Real.sqrt (Real.log (M : ℝ) / (n : ℝ))) * (s : ℝ) / (kappaRE X (s : ℝ) 1) ^ 2 =
      (8 * A / (kappaRE X (s : ℝ) 1) ^ 2) * σ * (s : ℝ) * Real.sqrt (Real.log (M : ℝ) / (n : ℝ)) by ring]
  · refine csSup_le ⟨_, βstar, hβstar_in, hβs, rfl⟩ ?_
    rintro _ ⟨β, hβin, hβsp, rfl⟩
    have h2 := (dantzig_parametric_det hn (by omega) hs hr X y hcol1 hRE hβsp hβin (hD ω)).2.1
    rw [hr2] at h2
    have heq : 16 * (A ^ 2 * σ ^ 2 * (Real.log (M : ℝ) / (n : ℝ))) * (s : ℝ) * (n : ℝ) / (kappaRE X (s : ℝ) 1) ^ 2 =
        (16 * A ^ 2 / (kappaRE X (s : ℝ) 1) ^ 2) * σ ^ 2 * (s : ℝ) * Real.log (M : ℝ) := by
      field_simp
    linarith
  · refine csSup_le ⟨_, βstar, hβstar_in, hβs, rfl⟩ ?_
    rintro _ ⟨β, hβin, hβsp, rfl⟩
    have h3 := (dantzig_parametric_det hn (by omega) hs hr X y hcol1 hRE hβsp hβin (hD ω)).2.2 m hsm hsmM hREm p hp1 hp2
    have heq : r / (kappaREm X s m 1) ^ 2 =
        A * σ / (kappaREm X s m 1) ^ 2 * Real.sqrt (Real.log (M : ℝ) / (n : ℝ)) := by
      dsimp only [r]; unfold lassoR; ring
    rw [heq] at h3; exact h3

end Audit.A6738
