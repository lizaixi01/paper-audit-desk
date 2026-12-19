import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7481

-- Formalisation and verification of arXiv:1404.6264v4:
-- Wei Shi, Qing Ling, Gang Wu, Wotao Yin,
-- EXTRA: An Exact First-Order Algorithm for Decentralized Consensus Optimization

def extraRow {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun j => X i j)

def extraConstMat {n p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin n) (Fin p) ℝ :=
  fun _ j => x j

def extraIsConsensual {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ i j : Fin n, extraRow X i = extraRow X j

noncomputable def extraFBar {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, f i x

def extraGradMat {n p : ℕ}
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  fun i j => grad i (extraRow X i) j

def extraFrobInner {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (A.transpose * B).trace

def extraFrobNormSq {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  extraFrobInner A A

def extraQuadForm {n p : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  (A.transpose * G * A).trace

def extraZNormSq {n p : ℕ} (Wt : Matrix (Fin n) (Fin n) ℝ)
    (Q X : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  extraFrobNormSq Q + extraQuadForm Wt X

def extraNullSpanOne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ v : Fin n → ℝ, M.mulVec v = 0 ↔ ∃ c : ℝ, v = fun _ => c


def extraAssump1 {n : ℕ} (G : SimpleGraph (Fin n))
    (W Wt : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  G.Connected ∧
  (∀ i j : Fin n, i ≠ j → ¬ G.Adj i j → W i j = 0 ∧ Wt i j = 0) ∧
  W.IsHermitian ∧
  Wt.IsHermitian ∧
  extraNullSpanOne (W - Wt) ∧
  (1 - Wt).mulVec (fun _ => 1) = 0 ∧
  Wt.PosDef ∧
  (((1 / 2 : ℝ) • (1 + W)) - Wt).PosSemidef ∧
  (Wt - W).PosSemidef

private def extraAssump1Core {n : ℕ} (W Wt : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  W.IsHermitian ∧
  Wt.IsHermitian ∧
  extraNullSpanOne (W - Wt) ∧
  (1 - Wt).mulVec (fun _ => 1) = 0 ∧
  Wt.PosDef ∧
  (((1 / 2 : ℝ) • (1 + W)) - Wt).PosSemidef ∧
  (Wt - W).PosSemidef

def extraAssump2 {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (L : Fin n → ℝ) : Prop :=
  ∀ i : Fin n,
    0 ≤ L i ∧
    ConvexOn ℝ Set.univ (f i) ∧
    (∀ x, HasGradientAt (f i) (grad i x) x) ∧
    (∀ x y, ‖grad i x - grad i y‖ ≤ L i * ‖x - y‖)

def extraIsOptimal {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ x, extraFBar f xStar ≤ extraFBar f x

def extraAssump3 {n p : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ) : Prop :=
  ∃ xStar, extraIsOptimal f xStar

def extraIsPsdSqrt {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  U.IsHermitian ∧ U.PosSemidef ∧ U * U = A

noncomputable def extraMinEig {n : ℕ} (hn : 0 < n)
    (Wt : Matrix (Fin n) (Fin n) ℝ) (hWt : Wt.IsHermitian) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) hWt.eigenvalues

def extraLf {n : ℕ} (hn : 0 < n) (L : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) L

def extraIter {n p : ℕ} (W Wt : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (α : ℝ) (x : ℕ → Matrix (Fin n) (Fin p) ℝ) : Prop :=
  x 1 = W * x 0 - α • extraGradMat grad (x 0) ∧
  ∀ k : ℕ,
    x (k + 2) =
      (1 + W) * x (k + 1) - Wt * x k -
        α • (extraGradMat grad (x (k + 1)) - extraGradMat grad (x k))

def extraQ {n p : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Matrix (Fin n) (Fin p) ℝ) (k : ℕ) : Matrix (Fin n) (Fin p) ℝ :=
  ∑ t ∈ Finset.range (k + 1), U * x t

def extraOptPair {n p : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (α : ℝ) (xStar qStar : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  (∃ P : Matrix (Fin n) (Fin p) ℝ, qStar = U * P) ∧
  U * qStar + α • extraGradMat grad xStar = 0 ∧
  U * xStar = 0

noncomputable def extraRunningMin (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  if hk : (Finset.Icc 1 k).Nonempty then (Finset.Icc 1 k).inf' hk a else 0

def extraRSCBar {n p : ℕ}
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin p)) (μ : ℝ) : Prop :=
  0 < μ ∧
  ∀ x : EuclideanSpace ℝ (Fin p),
    μ * ‖x - xStar‖ ^ 2 ≤
      inner ℝ ((1 / (n : ℝ)) • ∑ i : Fin n, (grad i x - grad i xStar)) (x - xStar)

def extraRSCG {n p : ℕ} (W Wt : Matrix (Fin n) (Fin n) ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (α : ℝ) (XStar : Matrix (Fin n) (Fin p) ℝ) (μg : ℝ) : Prop :=
  0 < μg ∧
  ∀ X : Matrix (Fin n) (Fin p) ℝ,
    μg * extraFrobNormSq (X - XStar) ≤
      extraFrobInner
        (extraGradMat grad X - extraGradMat grad XStar +
          (1 / (2 * α)) • ((Wt - W) * (X - XStar)))
        (X - XStar)

-- Formal statements of all 9 numbered claims in arXiv:1404.6264v4


-- Formal statements of the 4 revised claims in arXiv:1404.6264v4
-- (Theorem 3.3, Theorem 3.5, Proposition 3.6, Theorem 3.7)

-- Theorem 3.3
def claim_1 : Prop :=
  ∀ (n p : ℕ) (hn : 0 < n), 1 ≤ p →
  ∀ (G : SimpleGraph (Fin n)) (W Wt U : Matrix (Fin n) (Fin n) ℝ) (hA1 : extraAssump1 G W Wt),
    extraIsPsdSqrt (Wt - W) U →
  ∀ (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (L : Fin n → ℝ),
    extraAssump2 f grad L →
    extraAssump3 f →
  ∀ (α : ℝ),
    0 < α →
    α * extraLf hn L < 2 * extraMinEig hn Wt hA1.2.2.2.1 →
  ∀ (x : ℕ → Matrix (Fin n) (Fin p) ℝ),
    extraIter W Wt grad α x →
    (∀ (XStar QStar : Matrix (Fin n) (Fin p) ℝ),
      extraOptPair U grad α XStar QStar →
      ∀ k : ℕ,
        extraZNormSq Wt (extraQ U x k - QStar) (x k - XStar) -
          extraZNormSq Wt (extraQ U x (k + 1) - QStar) (x (k + 1) - XStar) ≥
          (1 - α * extraLf hn L / (2 * extraMinEig hn Wt hA1.2.2.2.1)) *
            extraZNormSq Wt (extraQ U x k - extraQ U x (k + 1)) (x k - x (k + 1))) ∧
    (∃ (XStar QStar : Matrix (Fin n) (Fin p) ℝ),
      extraOptPair U grad α XStar QStar ∧
      Filter.Tendsto (fun k => (extraQ U x k, x k)) Filter.atTop (nhds (QStar, XStar)))

-- Theorem 3.5
def claim_2 : Prop :=
  ∀ (n p : ℕ) (hn : 0 < n), 1 ≤ p →
  ∀ (G : SimpleGraph (Fin n)) (W Wt U : Matrix (Fin n) (Fin n) ℝ) (hA1 : extraAssump1 G W Wt),
    extraIsPsdSqrt (Wt - W) U →
  ∀ (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (L : Fin n → ℝ),
    extraAssump2 f grad L →
    extraAssump3 f →
  ∀ (α : ℝ),
    0 < α →
    α * extraLf hn L < 2 * extraMinEig hn Wt hA1.2.2.2.1 →
  ∀ (x : ℕ → Matrix (Fin n) (Fin p) ℝ),
    extraIter W Wt grad α x →
    let stepSq := fun t =>
      extraZNormSq Wt (extraQ U x t - extraQ U x (t + 1)) (x t - x (t + 1))
    let optRes := fun t =>
      extraQuadForm Wt (U * extraQ U x t + α • extraGradMat grad (x t))
    let conRes := fun t =>
      extraFrobNormSq (U * x t)
    ((fun k : ℕ => (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, stepSq t) =O[Filter.atTop]
      (fun k : ℕ => (1 : ℝ) / (k : ℝ))) ∧
    (extraRunningMin stepSq =o[Filter.atTop] (fun k : ℕ => (1 : ℝ) / (k : ℝ))) ∧
    ((fun k : ℕ => (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, optRes t) =O[Filter.atTop]
      (fun k : ℕ => (1 : ℝ) / (k : ℝ))) ∧
    ((fun k : ℕ => (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, conRes t) =O[Filter.atTop]
      (fun k : ℕ => (1 : ℝ) / (k : ℝ))) ∧
    (extraRunningMin optRes =o[Filter.atTop] (fun k : ℕ => (1 : ℝ) / (k : ℝ))) ∧
    (extraRunningMin conRes =o[Filter.atTop] (fun k : ℕ => (1 : ℝ) / (k : ℝ)))

-- Proposition 3.6 (faithful to printed statement, including the constant inequality)
def claim_3 : Prop :=
  ∀ (n p : ℕ), 0 < n → 1 ≤ p →
  ∀ (G : SimpleGraph (Fin n)) (W Wt : Matrix (Fin n) (Fin n) ℝ),
    extraAssump1 G W Wt →
  ∀ (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (L : Fin n → ℝ),
    extraAssump2 f grad L →
  ∀ (α : ℝ), 0 < α →
  ∀ (xStar : EuclideanSpace ℝ (Fin p)),
    extraIsOptimal f xStar →
    ((∃ μ, extraRSCBar grad xStar μ) ↔
      (∃ μg, extraRSCG W Wt grad α (extraConstMat xStar) μg)) ∧
    (∀ μ, extraRSCBar grad xStar μ →
      ∃ μg, μ ≤ μg ∧ extraRSCG W Wt grad α (extraConstMat xStar) μg)

-- Theorem 3.7
def claim_4 : Prop :=
  ∀ (n p : ℕ) (hn : 0 < n), 1 ≤ p →
  ∀ (G : SimpleGraph (Fin n)) (W Wt U : Matrix (Fin n) (Fin n) ℝ) (hA1 : extraAssump1 G W Wt),
    extraIsPsdSqrt (Wt - W) U →
  ∀ (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (L : Fin n → ℝ),
    extraAssump2 f grad L →
    extraAssump3 f →
  ∀ (α μg : ℝ),
    0 < α →
    0 < μg →
    α * (extraLf hn L) ^ 2 < 2 * μg * extraMinEig hn Wt hA1.2.2.2.1 →
  ∀ (x : ℕ → Matrix (Fin n) (Fin p) ℝ),
    extraIter W Wt grad α x →
  ∀ (XStar QStar : Matrix (Fin n) (Fin p) ℝ),
    extraOptPair U grad α XStar QStar →
    extraRSCG W Wt grad α XStar μg →
    ∃ δ : ℝ, 0 < δ ∧
      (∀ k : ℕ,
        extraZNormSq Wt (extraQ U x k - QStar) (x k - XStar) ≥
          (1 + δ) * extraZNormSq Wt (extraQ U x (k + 1) - QStar) (x (k + 1) - XStar)) ∧
      ((fun k : ℕ => extraZNormSq Wt (extraQ U x k - QStar) (x k - XStar)) =O[Filter.atTop]
        (fun k : ℕ => ((1 + δ) ^ k)⁻¹)) ∧
      ((fun k : ℕ => extraQuadForm Wt (x k - XStar)) =O[Filter.atTop]
        (fun k : ℕ => ((1 + δ) ^ k)⁻¹))

-- Internal statements of auxiliary propositions/lemmas from the paper (used in proofs below)
private def extraProp21 : Prop :=
  ∀ (n p : ℕ), 0 < n →
  ∀ (W : Matrix (Fin n) (Fin n) ℝ),
    extraNullSpanOne (1 - W) →
  ∀ (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)),
    (∀ i, ConvexOn ℝ Set.univ (f i)) →
    (∀ i x, HasGradientAt (f i) (grad i x) x) →
  ∀ (XStar : Matrix (Fin n) (Fin p) ℝ),
    XStar = W * XStar →
    (∀ j : Fin p, ∑ i : Fin n, extraGradMat grad XStar i j = 0) →
    ∀ i : Fin n, extraIsOptimal f (extraRow XStar i)

private def extraProp22 : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ (W Wt : Matrix (Fin n) (Fin n) ℝ),
    extraAssump1Core W Wt →
    extraNullSpanOne (1 - W) ∧
    ∀ μ : ℝ, (∃ v : Fin n → ℝ, v ≠ 0 ∧ W.mulVec v = μ • v) → -1 < μ ∧ μ ≤ 1

private def extraLemma31 : Prop :=
  ∀ (n p : ℕ), 0 < n →
  ∀ (W Wt U : Matrix (Fin n) (Fin n) ℝ),
    extraAssump1Core W Wt →
    extraIsPsdSqrt (Wt - W) U →
  ∀ (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (L : Fin n → ℝ),
    extraAssump2 f grad L →
    extraAssump3 f →
  ∀ (α : ℝ), 0 < α →
  ∀ (XStar : Matrix (Fin n) (Fin p) ℝ),
    (extraIsConsensual XStar ∧ ∀ i : Fin n, extraIsOptimal f (extraRow XStar i)) ↔
    (∃ QStar : Matrix (Fin n) (Fin p) ℝ, extraOptPair U grad α XStar QStar)

private def extraLemma32 : Prop :=
  ∀ (n p : ℕ), 0 < n →
  ∀ (W Wt U : Matrix (Fin n) (Fin n) ℝ),
    extraAssump1Core W Wt →
    extraIsPsdSqrt (Wt - W) U →
  ∀ (grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (α : ℝ), 0 < α →
  ∀ (x : ℕ → Matrix (Fin n) (Fin p) ℝ),
    extraIter W Wt grad α x →
  ∀ (XStar QStar : Matrix (Fin n) (Fin p) ℝ),
    extraOptPair U grad α XStar QStar →
  ∀ k : ℕ,
    (1 + W - (2 : ℝ) • Wt) * (x (k + 1) - XStar) + Wt * (x (k + 1) - x k) =
      -(U * (extraQ U x (k + 1) - QStar)) -
        α • (extraGradMat grad (x k) - extraGradMat grad XStar)

private def extraProp34 : Prop :=
  ∀ (a : ℕ → ℝ),
    (∀ k : ℕ, 0 ≤ a k) →
    Summable (fun t : ℕ => a (t + 1)) →
    Filter.Tendsto a Filter.atTop (nhds 0) ∧
    ((fun k : ℕ => (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, a t) =O[Filter.atTop]
      (fun k : ℕ => (1 : ℝ) / (k : ℝ))) ∧
    (extraRunningMin a =o[Filter.atTop] (fun k : ℕ => (1 : ℝ) / (k : ℝ)))

-- ============================================================================
-- Helper lemmas: Frobenius inner product, quadratic forms, and spectral bounds
-- ============================================================================

private lemma extraFrobInner_eq_sum {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobInner A B = ∑ i : Fin n, ∑ j : Fin p, A i j * B i j := by
  unfold extraFrobInner Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private lemma extraFrobInner_comm {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobInner A B = extraFrobInner B A := by
  rw [extraFrobInner_eq_sum, extraFrobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma extraFrobInner_add_left {n p : ℕ} (A B C : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobInner (A + B) C = extraFrobInner A C + extraFrobInner B C := by
  simp only [extraFrobInner_eq_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma extraFrobInner_add_right {n p : ℕ} (A B C : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobInner A (B + C) = extraFrobInner A B + extraFrobInner A C := by
  rw [extraFrobInner_comm, extraFrobInner_add_left, extraFrobInner_comm, extraFrobInner_comm C]

private lemma extraFrobInner_sub_left {n p : ℕ} (A B C : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobInner (A - B) C = extraFrobInner A C - extraFrobInner B C := by
  simp only [extraFrobInner_eq_sum, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma extraFrobInner_sub_right {n p : ℕ} (A B C : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobInner A (B - C) = extraFrobInner A B - extraFrobInner A C := by
  rw [extraFrobInner_comm, extraFrobInner_sub_left, extraFrobInner_comm, extraFrobInner_comm C]

private lemma extraFrobInner_neg_left {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobInner (-A) B = -extraFrobInner A B := by
  simp only [extraFrobInner_eq_sum, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma extraFrobInner_neg_right {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobInner A (-B) = -extraFrobInner A B := by
  rw [extraFrobInner_comm, extraFrobInner_neg_left, extraFrobInner_comm]

private lemma extraFrobInner_smul_left {n p : ℕ} (c : ℝ) (A B : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobInner (c • A) B = c * extraFrobInner A B := by
  simp only [extraFrobInner_eq_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma extraFrobInner_smul_right {n p : ℕ} (c : ℝ) (A B : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobInner A (c • B) = c * extraFrobInner A B := by
  rw [extraFrobInner_comm, extraFrobInner_smul_left, extraFrobInner_comm]

private lemma extraFrobInner_mul_left {n p : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (A B : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobInner (M * A) B = extraFrobInner A (M.transpose * B) := by
  unfold extraFrobInner
  rw [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma extraIsHermitian_transpose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : M.transpose = M := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM

private lemma extraFrobInner_mul_herm {n p : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (A B : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobInner (M * A) B = extraFrobInner A (M * B) := by
  rw [extraFrobInner_mul_left, extraIsHermitian_transpose hM]

private lemma extraQuadForm_eq_frobInner {n p : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin p) ℝ) :
    extraQuadForm G A = extraFrobInner A (G * A) := by
  unfold extraQuadForm extraFrobInner
  rw [Matrix.mul_assoc]

private lemma extraQuadForm_eq_col_sum {n p : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin p) ℝ) :
    extraQuadForm G A = ∑ j : Fin p, (fun i => A i j) ⬝ᵥ G.mulVec (fun i => A i j) := by
  rw [extraQuadForm_eq_frobInner, extraFrobInner_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply]

private lemma extraFrobNormSq_eq_sum_sq {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobNormSq A = ∑ i : Fin n, ∑ j : Fin p, (A i j) ^ 2 := by
  unfold extraFrobNormSq
  rw [extraFrobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq (A i j)).symm

private lemma extraFrobNormSq_eq_row_norm_sq {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobNormSq A = ∑ i : Fin n, ‖extraRow A i‖ ^ 2 := by
  rw [extraFrobNormSq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [extraRow, Real.norm_eq_abs, sq_abs]

private lemma extraFrobNormSq_eq_col_dot {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobNormSq A = ∑ j : Fin p, (fun i => A i j) ⬝ᵥ (fun i => A i j) := by
  rw [extraFrobNormSq_eq_sum_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [dotProduct, sq]

private lemma extraFrobNormSq_nonneg {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    0 ≤ extraFrobNormSq A := by
  rw [extraFrobNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma extraFrobInner_row_sum {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobInner A B = ∑ i : Fin n, inner ℝ (extraRow A i) (extraRow B i) := by
  rw [extraFrobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, extraRow]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma extraFrobInner_le_young {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) {t : ℝ}
    (ht : 0 < t) :
    2 * extraFrobInner A B ≤ t * extraFrobNormSq A + (1 / t) * extraFrobNormSq B := by
  rw [extraFrobInner_eq_sum, extraFrobNormSq_eq_sum_sq, extraFrobNormSq_eq_sum_sq]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsq : 0 ≤ (t * A i j - B i j) ^ 2 := sq_nonneg _
  have hdiv : 0 ≤ (t * A i j - B i j) ^ 2 / t := div_nonneg hsq ht.le
  have hident :
      t * (A i j) ^ 2 + 1 / t * (B i j) ^ 2 - 2 * (A i j * B i j) =
        (t * A i j - B i j) ^ 2 / t := by
    field_simp [ht.ne']
    ring
  linarith

private lemma extraFrobNormSq_add_le {n p : ℕ} (A B : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobNormSq (A + B) ≤ 2 * extraFrobNormSq A + 2 * extraFrobNormSq B := by
  have h : extraFrobNormSq (A + B) =
      extraFrobNormSq A + 2 * extraFrobInner A B + extraFrobNormSq B := by
    unfold extraFrobNormSq
    rw [extraFrobInner_add_left, extraFrobInner_add_right, extraFrobInner_add_right,
      extraFrobInner_comm B A]
    ring
  have hy := extraFrobInner_le_young A B zero_lt_one
  linarith

private lemma extraFrobNormSq_add4_le {n p : ℕ} (A B C D : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobNormSq (A + B + C + D) ≤
      4 * extraFrobNormSq A + 4 * extraFrobNormSq B +
      4 * extraFrobNormSq C + 4 * extraFrobNormSq D := by
  have h1 := extraFrobNormSq_add_le (A + B) (C + D)
  have h2 := extraFrobNormSq_add_le A B
  have h3 := extraFrobNormSq_add_le C D
  have hEq : A + B + C + D = (A + B) + (C + D) := by abel
  rw [hEq]
  linarith

private lemma extraQuadForm_polar {n p : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.IsHermitian) (A B : Matrix (Fin n) (Fin p) ℝ) :
    2 * extraFrobInner A (G * B) =
      extraQuadForm G (A + B) - extraQuadForm G A - extraQuadForm G B := by
  simp only [extraQuadForm_eq_frobInner, Matrix.mul_add, extraFrobInner_add_left,
    extraFrobInner_add_right]
  have hsym : extraFrobInner B (G * A) = extraFrobInner A (G * B) := by
    rw [extraFrobInner_comm, extraFrobInner_mul_herm hG]
  linarith

private lemma extraQuadForm_three_point {n p : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.IsHermitian) (A B C : Matrix (Fin n) (Fin p) ℝ) :
    2 * extraFrobInner (B - A) (G * (C - B)) =
      extraQuadForm G (A - C) - extraQuadForm G (B - C) - extraQuadForm G (A - B) := by
  have hsub : A - C = (A - B) + (B - C) := by abel
  have h1 := extraQuadForm_polar hG (A - B) (B - C)
  rw [← hsub] at h1
  have h2 : B - A = -(A - B) := by abel
  have h3 : C - B = -(B - C) := by abel
  rw [h2, h3, Matrix.mul_neg, extraFrobInner_neg_left, extraFrobInner_neg_right, neg_neg]
  linarith

private lemma extraQuadForm_add_matrix {n p : ℕ} (G1 G2 : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin p) ℝ) :
    extraQuadForm (G1 + G2) A = extraQuadForm G1 A + extraQuadForm G2 A := by
  simp only [extraQuadForm_eq_frobInner, Matrix.add_mul, extraFrobInner_add_right]

private lemma extraQuadForm_sub_matrix {n p : ℕ} (G1 G2 : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin p) ℝ) :
    extraQuadForm (G1 - G2) A = extraQuadForm G1 A - extraQuadForm G2 A := by
  simp only [extraQuadForm_eq_frobInner, Matrix.sub_mul, extraFrobInner_sub_right]

private lemma extraQuadForm_smul_matrix {n p : ℕ} (c : ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin p) ℝ) :
    extraQuadForm (c • G) A = c * extraQuadForm G A := by
  simp only [extraQuadForm_eq_frobInner, Matrix.smul_mul, extraFrobInner_smul_right]

private lemma extraQuadForm_one {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    extraQuadForm (1 : Matrix (Fin n) (Fin n) ℝ) A = extraFrobNormSq A := by
  simp only [extraQuadForm_eq_frobInner, Matrix.one_mul, extraFrobNormSq]

private lemma extraQuadForm_sq_eq {n p : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsHermitian) (A : Matrix (Fin n) (Fin p) ℝ) :
    extraQuadForm (U * U) A = extraFrobNormSq (U * A) := by
  rw [extraQuadForm_eq_frobInner, Matrix.mul_assoc, ← extraFrobInner_mul_herm hU]
  rfl

private lemma extraPosSemidef_quadForm_nonneg {n p : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosSemidef) (A : Matrix (Fin n) (Fin p) ℝ) :
    0 ≤ extraQuadForm G A := by
  rw [extraQuadForm_eq_col_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  simpa [star_trivial] using hG.dotProduct_mulVec_nonneg (fun i => A i j)

private lemma extraQuadForm_le_of_sub_posSemidef {n p : ℕ} {G1 G2 : Matrix (Fin n) (Fin n) ℝ}
    (h : (G2 - G1).PosSemidef) (A : Matrix (Fin n) (Fin p) ℝ) :
    extraQuadForm G1 A ≤ extraQuadForm G2 A := by
  have hnn := extraPosSemidef_quadForm_nonneg h A
  rw [extraQuadForm_sub_matrix] at hnn
  linarith

-- Spectral decomposition helpers for real symmetric matrices

private lemma extraDot_eq_inner {n : ℕ} (u v : Fin n → ℝ) :
    u ⬝ᵥ v = inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma extraHermitian_quad_expansion {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (v : Fin n → ℝ) :
    v ⬝ᵥ A.mulVec v =
      ∑ i : Fin n, hA.eigenvalues i * (inner ℝ (hA.eigenvectorBasis i) (WithLp.toLp 2 v)) ^ 2 := by
  set b := hA.eigenvectorBasis
  set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hx : x = ∑ i : Fin n, (inner ℝ (b i) x) • b i := (b.sum_repr' x).symm
  have hv : v = ∑ i : Fin n, (inner ℝ (b i) x) • (b i).ofLp := by
    ext k
    have hxk := congrArg (fun y : EuclideanSpace ℝ (Fin n) => y k) hx
    simpa [x] using hxk
  have hAv : A.mulVec v = ∑ i : Fin n, (inner ℝ (b i) x * hA.eigenvalues i) • (b i).ofLp := by
    rw [hv, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis i, smul_smul]
  rw [extraDot_eq_inner]
  have hAv_lp : WithLp.toLp 2 (A.mulVec v) =
      ∑ i : Fin n, (inner ℝ (b i) x * hA.eigenvalues i) • b i := by
    ext k
    have := congrArg (fun f : Fin n → ℝ => f k) hAv
    simpa using this
  rw [hAv_lp, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, real_inner_comm x (b i)]
  ring

private lemma extraHermitian_norm_sq_expansion {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (v : Fin n → ℝ) :
    v ⬝ᵥ v = ∑ i : Fin n, (inner ℝ (hA.eigenvectorBasis i) (WithLp.toLp 2 v)) ^ 2 := by
  set b := hA.eigenvectorBasis
  set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have h1 : v ⬝ᵥ v = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, x, Real.norm_eq_abs, sq]
  have h2 : ‖b.repr x‖ ^ 2 = ‖x‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
  rw [h1, ← h2, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [b.repr_apply_apply x i, Real.norm_eq_abs, sq_abs]

private lemma extraHermitian_mulVec_eq_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (v : Fin n → ℝ) :
    A.mulVec v = 0 ↔
      ∀ i : Fin n, hA.eigenvalues i = 0 ∨ inner ℝ (hA.eigenvectorBasis i) (WithLp.toLp 2 v) = 0 := by
  set b := hA.eigenvectorBasis
  set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hx : x = ∑ i : Fin n, (inner ℝ (b i) x) • b i := (b.sum_repr' x).symm
  have hv : v = ∑ i : Fin n, (inner ℝ (b i) x) • (b i).ofLp := by
    ext k
    have hxk := congrArg (fun y : EuclideanSpace ℝ (Fin n) => y k) hx
    simpa [x] using hxk
  have hAv_lp : WithLp.toLp 2 (A.mulVec v) =
      ∑ i : Fin n, (inner ℝ (b i) x * hA.eigenvalues i) • b i := by
    have hAv : A.mulVec v = ∑ i : Fin n, (inner ℝ (b i) x * hA.eigenvalues i) • (b i).ofLp := by
      rw [hv, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis i, smul_smul]
    ext k
    have := congrArg (fun f : Fin n → ℝ => f k) hAv
    simpa using this
  constructor
  · intro hzero i
    have hlp : WithLp.toLp 2 (A.mulVec v) = 0 := by
      ext k; simp [hzero]
    have hinner : inner ℝ (b i) (∑ j : Fin n, (inner ℝ (b j) x * hA.eigenvalues j) • b j) = 0 := by
      rw [← hAv_lp, hlp, inner_zero_right]
    rw [inner_sum, Finset.sum_eq_single i] at hinner
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one] at hinner
      rcases mul_eq_zero.mp hinner with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
    · intro j _ hji
      rw [inner_smul_right, b.orthonormal.2 (Ne.symm hji), mul_zero]
    · intro hni; exact (hni (Finset.mem_univ i)).elim
  · intro h
    have hlp : WithLp.toLp 2 (A.mulVec v) = 0 := by
      rw [hAv_lp]
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases h i with h1 | h2
      · simp [h1]
      · simp [h2]
    ext k
    have := congrArg (fun y : EuclideanSpace ℝ (Fin n) => y k) hlp
    simpa using this

private lemma extraPosSemidef_mulVec_eq_zero_of_dot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {v : Fin n → ℝ} (hv : v ⬝ᵥ A.mulVec v = 0) :
    A.mulVec v = 0 := by
  have hH : A.IsHermitian := hA.isHermitian
  have heig : ∀ i, 0 ≤ hH.eigenvalues i := hH.posSemidef_iff_eigenvalues_nonneg.mp hA
  rw [extraHermitian_quad_expansion hH v] at hv
  rw [extraHermitian_mulVec_eq_zero_iff hH v]
  intro i
  have hterm : hH.eigenvalues i * (inner ℝ (hH.eigenvectorBasis i) (WithLp.toLp 2 v)) ^ 2 = 0 := by
    have hnonneg : ∀ j ∈ Finset.univ,
        0 ≤ hH.eigenvalues j * (inner ℝ (hH.eigenvectorBasis j) (WithLp.toLp 2 v)) ^ 2 :=
      fun j _ => mul_nonneg (heig j) (sq_nonneg _)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hv i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hterm with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (sq_eq_zero_iff.mp h2)

private lemma extraHermitian_quad_ge_of_eig_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : ∀ i : Fin n, c ≤ hA.eigenvalues i) (v : Fin n → ℝ) :
    c * (v ⬝ᵥ v) ≤ v ⬝ᵥ A.mulVec v := by
  rw [extraHermitian_quad_expansion hA v, extraHermitian_norm_sq_expansion hA v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)

private lemma extraHermitian_quad_le_of_eig_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : ∀ i : Fin n, hA.eigenvalues i ≤ c) (v : Fin n → ℝ) :
    v ⬝ᵥ A.mulVec v ≤ c * (v ⬝ᵥ v) := by
  rw [extraHermitian_quad_expansion hA v, extraHermitian_norm_sq_expansion hA v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)

private lemma extraMinEig_pos {n : ℕ} (hn : 0 < n) {Wt : Matrix (Fin n) (Fin n) ℝ}
    (hWt : Wt.PosDef) :
    0 < extraMinEig hn Wt hWt.isHermitian := by
  unfold extraMinEig
  rw [Finset.lt_inf'_iff]
  intro i _
  exact hWt.isHermitian.posDef_iff_eigenvalues_pos.mp hWt i

private lemma extraMinEig_le_quadForm {n p : ℕ} (hn : 0 < n) {Wt : Matrix (Fin n) (Fin n) ℝ}
    (hWt : Wt.IsHermitian) (A : Matrix (Fin n) (Fin p) ℝ) :
    extraMinEig hn Wt hWt * extraFrobNormSq A ≤ extraQuadForm Wt A := by
  rw [extraQuadForm_eq_col_sum, extraFrobNormSq_eq_col_dot, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine extraHermitian_quad_ge_of_eig_ge hWt (fun i => ?_) (fun i => A i j)
  exact Finset.inf'_le _ (Finset.mem_univ i)

private lemma extraExists_upper_quadForm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ),
      extraQuadForm A X ≤ C * extraFrobNormSq X := by
  refine ⟨1 + ∑ i : Fin n, |hA.eigenvalues i|, by
    have : 0 ≤ ∑ i : Fin n, |hA.eigenvalues i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith, fun p X => ?_⟩
  rw [extraQuadForm_eq_col_sum, extraFrobNormSq_eq_col_dot, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine extraHermitian_quad_le_of_eig_le hA (fun i => ?_) (fun i => X i j)
  have h1 : hA.eigenvalues i ≤ |hA.eigenvalues i| := le_abs_self _
  have h2 : |hA.eigenvalues i| ≤ ∑ k : Fin n, |hA.eigenvalues k| :=
    Finset.single_le_sum (f := fun k => |hA.eigenvalues k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  linarith

private lemma extraExists_opNormSq_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ),
      extraFrobNormSq (M * X) ≤ C * extraFrobNormSq X := by
  have hH : (M.transpose * M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  obtain ⟨C, hCpos, hC⟩ := extraExists_upper_quadForm hH
  refine ⟨C, hCpos.le, fun p X => ?_⟩
  have heq : extraFrobNormSq (M * X) = extraQuadForm (M.transpose * M) X := by
    rw [extraQuadForm_eq_frobInner, Matrix.mul_assoc, ← extraFrobInner_mul_left]
    rfl
  rw [heq]
  exact hC p X

-- Spectral coercivity on the range of a real symmetric PSD matrix
private lemma extraPsd_range_coercive {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsHermitian) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) (P : Matrix (Fin n) (Fin p) ℝ),
      c * extraFrobNormSq (U * P) ≤ extraFrobNormSq (U * (U * P)) := by
  let S := Finset.univ.filter (fun i : Fin n => hU.eigenvalues i ≠ 0)
  by_cases hS : S.Nonempty
  · let m := S.inf' hS (fun i => (hU.eigenvalues i) ^ 2)
    have hm : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      have hne : hU.eigenvalues i ≠ 0 := (Finset.mem_filter.mp hi).2
      exact sq_pos_of_ne_zero hne
    refine ⟨m, hm, fun p P => ?_⟩
    have h1 : extraFrobNormSq (U * P) = extraQuadForm (U * U) P := (extraQuadForm_sq_eq hU P).symm
    have h2 : extraFrobNormSq (U * (U * P)) = extraQuadForm (U * U) (U * P) :=
      (extraQuadForm_sq_eq hU (U * P)).symm
    rw [h2, extraQuadForm_eq_col_sum, extraFrobNormSq_eq_col_dot, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    set v : Fin n → ℝ := fun i => (U * P) i j
    set w : Fin n → ℝ := fun i => P i j
    have hv_eq : v = U.mulVec w := by
      ext i; simp [v, w, Matrix.mulVec, Matrix.mul_apply, dotProduct]
    have hUv_quad : v ⬝ᵥ (U * U).mulVec v =
        ∑ i : Fin n, (hU.eigenvalues i) ^ 2 *
          (inner ℝ (hU.eigenvectorBasis i) (WithLp.toLp 2 v)) ^ 2 := by
      have hU2 : (U * U).mulVec v = U.mulVec (U.mulVec v) := (Matrix.mulVec_mulVec v U U).symm
      have hdot : v ⬝ᵥ (U * U).mulVec v = (U.mulVec v) ⬝ᵥ (U.mulVec v) := by
        rw [hU2, Matrix.dotProduct_mulVec]
        have hT : U.transpose = U := extraIsHermitian_transpose hU
        rw [← Matrix.mulVec_transpose, hT]
      rw [hdot, extraHermitian_norm_sq_expansion hU (U.mulVec v)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hinner : inner ℝ (hU.eigenvectorBasis i) (WithLp.toLp 2 (U.mulVec v)) =
          hU.eigenvalues i * inner ℝ (hU.eigenvectorBasis i) (WithLp.toLp 2 v) := by
        rw [← extraDot_eq_inner, Matrix.dotProduct_mulVec]
        have hT : U.transpose = U := extraIsHermitian_transpose hU
        rw [← Matrix.mulVec_transpose, hT, hU.mulVec_eigenvectorBasis i, smul_dotProduct,
          extraDot_eq_inner]
        rfl
      rw [hinner]
      ring
    rw [hUv_quad, extraHermitian_norm_sq_expansion hU v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : hU.eigenvalues i = 0
    · have hcoef : inner ℝ (hU.eigenvectorBasis i) (WithLp.toLp 2 v) = 0 := by
        rw [hv_eq, ← extraDot_eq_inner, Matrix.dotProduct_mulVec]
        have hT : U.transpose = U := extraIsHermitian_transpose hU
        rw [← Matrix.mulVec_transpose, hT, hU.mulVec_eigenvectorBasis i, hi, zero_smul,
          zero_dotProduct]
      simp [hcoef]
    · have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hle : m ≤ (hU.eigenvalues i) ^ 2 := Finset.inf'_le _ hmem
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · refine ⟨1, zero_lt_one, fun p P => ?_⟩
    have hzero : U * P = 0 := by
      ext r c
      have hmul : U.mulVec (fun k => P k c) = 0 := by
        rw [extraHermitian_mulVec_eq_zero_iff hU]
        intro i
        left
        by_contra hne
        exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
      simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using congrFun hmul r
    simp [hzero, extraFrobNormSq, extraFrobInner]

-- Coercivity on the orthogonal complement of ker(Wt - W) for Theorem 3.5
private lemma extraQuadForm_le_mul_of_null_subset {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.IsHermitian)
    (hnull : ∀ v : Fin n → ℝ, A.mulVec v = 0 → B.mulVec v = 0) :
    ∃ υ : ℝ, 0 ≤ υ ∧ ∀ (p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ),
      extraQuadForm B X ≤ υ * extraQuadForm A X := by
  have hAH : A.IsHermitian := hA.isHermitian
  have heigA : ∀ i, 0 ≤ hAH.eigenvalues i := hAH.posSemidef_iff_eigenvalues_nonneg.mp hA
  obtain ⟨CB, hCBpos, hCB⟩ := extraExists_upper_quadForm hB
  let S := Finset.univ.filter (fun i : Fin n => hAH.eigenvalues i ≠ 0)
  by_cases hS : S.Nonempty
  · let m := S.inf' hS hAH.eigenvalues
    have hm : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      exact lt_of_le_of_ne (heigA i) (Ne.symm (Finset.mem_filter.mp hi).2)
    refine ⟨CB / m, div_nonneg hCBpos.le hm.le, fun p X => ?_⟩
    rw [extraQuadForm_eq_col_sum, extraQuadForm_eq_col_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    set v : Fin n → ℝ := fun i => X i j
    set b := hAH.eigenvectorBasis
    set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    let v0 : Fin n → ℝ :=
      ∑ i ∈ Finset.univ.filter (fun i => hAH.eigenvalues i = 0),
        (inner ℝ (b i) x) • (b i).ofLp
    let v1 : Fin n → ℝ :=
      ∑ i ∈ S, (inner ℝ (b i) x) • (b i).ofLp
    have hv_split : v = v0 + v1 := by
      have hx : x = ∑ i : Fin n, (inner ℝ (b i) x) • b i := (b.sum_repr' x).symm
      have hv_all : v = ∑ i : Fin n, (inner ℝ (b i) x) • (b i).ofLp := by
        ext k
        have hxk := congrArg (fun y : EuclideanSpace ℝ (Fin n) => y k) hx
        simpa [x] using hxk
      rw [hv_all]
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin n => hAH.eigenvalues i = 0)
        (fun i => (inner ℝ (b i) x) • (b i).ofLp)).symm
      exact hpart
    have hAv0 : A.mulVec v0 = 0 := by
      simp only [v0, Matrix.mulVec_sum, Matrix.mulVec_smul]
      refine Finset.sum_eq_zero fun i hi => ?_
      have h0 : hAH.eigenvalues i = 0 := (Finset.mem_filter.mp hi).2
      rw [hAH.mulVec_eigenvectorBasis i, h0, zero_smul, smul_zero]
    have hBv0 : B.mulVec v0 = 0 := hnull v0 hAv0
    have hBT : B.transpose = B := extraIsHermitian_transpose hB
    have hvBv : v ⬝ᵥ B.mulVec v = v1 ⬝ᵥ B.mulVec v1 := by
      rw [hv_split, Matrix.mulVec_add, hBv0, zero_add, add_dotProduct]
      have hcross : v0 ⬝ᵥ B.mulVec v1 = 0 := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBT, hBv0, zero_dotProduct]
      linarith
    have hB_le : v1 ⬝ᵥ B.mulVec v1 ≤ CB * (v1 ⬝ᵥ v1) := by
      have hmat : extraQuadForm B (Matrix.of (fun i (_ : Fin 1) => v1 i)) ≤
          CB * extraFrobNormSq (Matrix.of (fun i (_ : Fin 1) => v1 i)) :=
        hCB 1 _
      simpa [extraQuadForm_eq_col_sum, extraFrobNormSq_eq_col_dot] using hmat
    have hv1_norm : v1 ⬝ᵥ v1 = ∑ i ∈ S, (inner ℝ (b i) x) ^ 2 := by
      have hv1_lp : WithLp.toLp 2 v1 = ∑ i ∈ S, (inner ℝ (b i) x) • b i := by
        ext k; simp [v1]
      rw [extraDot_eq_inner, hv1_lp, inner_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_smul_right, sum_inner]
      have hsum : ∑ k ∈ S, inner ℝ ((inner ℝ (b k) x) • b k) (b i) = inner ℝ (b i) x := by
        rw [Finset.sum_eq_single i]
        · rw [inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
          simp
        · intro k _ hki
          rw [inner_smul_left, b.orthonormal.2 hki, mul_zero]
        · intro hni; exact (hni hi).elim
      rw [hsum]; ring
    have hvAv : v ⬝ᵥ A.mulVec v = ∑ i ∈ S, hAH.eigenvalues i * (inner ℝ (b i) x) ^ 2 := by
      rw [extraHermitian_quad_expansion hAH v]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => hAH.eigenvalues i ≠ 0)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i => ¬hAH.eigenvalues i ≠ 0),
          hAH.eigenvalues i * (inner ℝ (b i) x) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have h0 : hAH.eigenvalues i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
        simp [h0]
      linarith
    have hm_le : m * (v1 ⬝ᵥ v1) ≤ v ⬝ᵥ A.mulVec v := by
      rw [hv1_norm, hvAv, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ hi) (sq_nonneg _)
    rw [hvBv]
    calc v1 ⬝ᵥ B.mulVec v1 ≤ CB * (v1 ⬝ᵥ v1) := hB_le
      _ = (CB / m) * (m * (v1 ⬝ᵥ v1)) := by field_simp [hm.ne']
      _ ≤ (CB / m) * (v ⬝ᵥ A.mulVec v) :=
          mul_le_mul_of_nonneg_left hm_le (div_nonneg hCBpos.le hm.le)
  · refine ⟨0, le_rfl, fun p X => ?_⟩
    rw [zero_mul, extraQuadForm_eq_col_sum]
    have hBzero : ∀ v : Fin n → ℝ, B.mulVec v = 0 := fun v => by
      apply hnull
      rw [extraHermitian_mulVec_eq_zero_iff hAH]
      intro i
      left
      by_contra hne
      exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
    have hsum0 : ∑ j : Fin p, (fun i => X i j) ⬝ᵥ B.mulVec (fun i => X i j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hBzero, dotProduct_zero]
    linarith

-- ============================================================================
-- Helper lemmas: Convexity, first-order optimality, descent, Baillon-Haddad
-- ============================================================================

private lemma extraHasDerivAt_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g : E → E}
    (hg : ∀ z, HasGradientAt f (g z) z) (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • d)) (inner ℝ (g (x + t • d)) d) t := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    have := (hasDerivAt_id t).smul_const d
    simpa using this.const_add x
  have h2 : HasFDerivAt f (InnerProductSpace.toDual ℝ E (g (x + t • d))) (x + t • d) :=
    (hg (x + t • d)).hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ => f (x + s • d))
      ((InnerProductSpace.toDual ℝ E (g (x + t • d))) d) t :=
    h2.comp_hasDerivAt t h1
  rwa [InnerProductSpace.toDual_apply_apply] at h3

private lemma extraConvex_first_order {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ Set.univ f) (hg : ∀ z, HasGradientAt f (g z) z) (x y : E) :
    f x + inner ℝ (g x) (y - x) ≤ f y := by
  let φ : ℝ → ℝ := fun t => f (x + t • (y - x))
  have hderiv : HasDerivAt φ (inner ℝ (g x) (y - x)) 0 := by
    simpa [φ] using extraHasDerivAt_line hg x (y - x) 0
  have hslope : Filter.Tendsto (fun t : ℝ => (φ t - φ 0) / t) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (inner ℝ (g x) (y - x))) := by
    have := hderiv.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using this
  have hle : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (φ t - φ 0) / t ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hcx := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring)
    rw [← hcomb] at hcx
    simp only [smul_eq_mul] at hcx
    have hφ0 : φ 0 = f x := by simp [φ]
    have hnum : φ t - φ 0 ≤ t * (f y - f x) := by
      rw [hφ0]
      dsimp only [φ]
      linarith
    exact (div_le_iff₀ ht0).mpr (by linarith)
  have hlim : inner ℝ (g x) (y - x) ≤ f y - f x := le_of_tendsto hslope hle
  linarith

private lemma extraSmooth_descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ z, HasGradientAt f (g z) z)
    (hlip : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (x y : E) :
    f y ≤ f x + inner ℝ (g x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
  let d := y - x
  let φ : ℝ → ℝ := fun t => f (x + t • d)
  let φ' : ℝ → ℝ := fun t => inner ℝ (g (x + t • d)) d
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t :=
    fun t _ => extraHasDerivAt_line hg x d t
  have hcont_g : Continuous g := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun v hv => ?_⟩
    rw [dist_eq_norm] at hv ⊢
    calc ‖g v - g u‖ ≤ L * ‖v - u‖ := hlip v u
      _ ≤ (L + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hv (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hcont_φ' : Continuous φ' :=
    Continuous.inner (hcont_g.comp (continuous_const.add (continuous_id.smul continuous_const)))
      continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_φ'.intervalIntegrable 0 1)
  have hφ1 : φ 1 = f y := by simp [φ, d]
  have hφ0 : φ 0 = f x := by simp [φ]
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      φ' t ≤ inner ℝ (g x) d + L * ‖d‖ ^ 2 * t := by
    intro t ht
    have hdiff : φ' t - inner ℝ (g x) d = inner ℝ (g (x + t • d) - g x) d := by
      simp [φ', inner_sub_left]
    have hcs : inner ℝ (g (x + t • d) - g x) d ≤ ‖g (x + t • d) - g x‖ * ‖d‖ :=
      real_inner_le_norm _ _
    have hlip_t : ‖g (x + t • d) - g x‖ ≤ L * (t * ‖d‖) := by
      have h1 := hlip (x + t • d) x
      have h2 : x + t • d - x = t • d := by abel
      rw [h2, norm_smul, Real.norm_of_nonneg ht.1] at h1
      exact h1
    have hmul : ‖g (x + t • d) - g x‖ * ‖d‖ ≤ L * (t * ‖d‖) * ‖d‖ :=
      mul_le_mul_of_nonneg_right hlip_t (norm_nonneg _)
    linarith [hdiff, hcs, hmul, show L * (t * ‖d‖) * ‖d‖ = L * ‖d‖ ^ 2 * t by ring]
  have hint_le : ∫ t in (0 : ℝ)..1, φ' t ≤
      ∫ t in (0 : ℝ)..1, (inner ℝ (g x) d + L * ‖d‖ ^ 2 * t) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hcont_φ'.intervalIntegrable 0 1) ?_ hbound
    exact (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint_rhs : ∫ t in (0 : ℝ)..1, (inner ℝ (g x) d + L * ‖d‖ ^ 2 * t) =
      inner ℝ (g x) d + (L / 2) * ‖d‖ ^ 2 := by
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => inner ℝ (g x) d * s + (L * ‖d‖ ^ 2 / 2) * s ^ 2)
          (inner ℝ (g x) d + L * ‖d‖ ^ 2 * t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => inner ℝ (g x) d * s) (inner ℝ (g x) d) t := by
        simpa using (hasDerivAt_id t).const_mul (inner ℝ (g x) d)
      have h2 : HasDerivAt (fun s : ℝ => (L * ‖d‖ ^ 2 / 2) * s ^ 2)
          ((L * ‖d‖ ^ 2 / 2) * (2 * t)) t := by
        simpa [pow_one] using (hasDerivAt_pow 2 t).const_mul (L * ‖d‖ ^ 2 / 2)
      have h3 := h1.add h2
      convert h3 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    ring
  rw [hφ1, hφ0] at hftc
  linarith

private lemma extraBaillonHaddad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {g : E → E} {L : ℝ} (hL : 0 < L)
    (hconv : ConvexOn ℝ Set.univ f) (hg : ∀ z, HasGradientAt f (g z) z)
    (hlip : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (x y : E) :
    (1 / L) * ‖g y - g x‖ ^ 2 ≤ inner ℝ (g y - g x) (y - x) := by
  have haux : ∀ a b : E, (1 / (2 * L)) * ‖g b - g a‖ ^ 2 ≤
      f b - f a - inner ℝ (g a) (b - a) := by
    intro a b
    let φ : E → ℝ := fun z => f z - inner ℝ (g a) z
    let gφ : E → E := fun z => g z - g a
    have hgφ : ∀ z, HasGradientAt φ (gφ z) z := by
      intro z
      have hlin : HasGradientAt (fun z : E => inner ℝ (g a) z) (g a) z := by
        rw [hasGradientAt_iff_hasFDerivAt]
        exact (InnerProductSpace.toDual ℝ E (g a)).hasFDerivAt
      rw [hasGradientAt_iff_hasFDerivAt]
      have hsub : HasFDerivAt (fun w : E => f w - inner ℝ (g a) w)
          (InnerProductSpace.toDual ℝ E (g z) - InnerProductSpace.toDual ℝ E (g a)) z :=
        (hg z).hasFDerivAt.sub hlin.hasFDerivAt
      simpa [φ, gφ, map_sub] using hsub
    have hlipφ : ∀ u v, ‖gφ u - gφ v‖ ≤ L * ‖u - v‖ := by
      intro u v
      have : gφ u - gφ v = g u - g v := by simp [gφ]
      rw [this]
      exact hlip u v
    have hmin : ∀ z, φ a ≤ φ z := by
      intro z
      have hfo := extraConvex_first_order hconv hg a z
      have hlin : inner ℝ (g a) (z - a) = inner ℝ (g a) z - inner ℝ (g a) a :=
        inner_sub_right _ _ _
      dsimp only [φ]
      linarith
    let z0 := b - (1 / L) • gφ b
    have hdesc := extraSmooth_descent hL.le hgφ hlipφ b z0
    have hz0 : z0 - b = -(1 / L) • gφ b := by
      simp [z0, neg_smul]
    rw [hz0, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos (div_pos one_pos hL)] at hdesc
    have hsimpl : -(1 / L) * ‖gφ b‖ ^ 2 + L / 2 * (1 / L * ‖gφ b‖) ^ 2 =
        -(1 / (2 * L)) * ‖gφ b‖ ^ 2 := by
      field_simp [hL.ne']
      ring
    have hle1 : φ a ≤ φ z0 := hmin z0
    have hφdiff : φ b - φ a = f b - f a - inner ℝ (g a) (b - a) := by
      simp only [φ, inner_sub_right]
      ring
    linarith [hle1, hdesc, hsimpl, hφdiff]
  have h1 := haux x y
  have h2 := haux y x
  have hnorm : ‖g x - g y‖ = ‖g y - g x‖ := norm_sub_rev _ _
  rw [hnorm] at h2
  have hinner : inner ℝ (g x) (y - x) + inner ℝ (g y) (x - y) =
      -inner ℝ (g y - g x) (y - x) := by
    have : x - y = -(y - x) := by abel
    rw [this, inner_neg_right, inner_sub_left]
    ring
  have hsum : (1 / (2 * L)) * ‖g y - g x‖ ^ 2 + (1 / (2 * L)) * ‖g y - g x‖ ^ 2 =
      (1 / L) * ‖g y - g x‖ ^ 2 := by
    field_simp [hL.ne']
    ring
  linarith

private lemma extraSmooth_cocoercive_mat {n p : ℕ} (hn : 0 < n)
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {L : Fin n → ℝ} (hA2 : extraAssump2 f grad L)
    (hLf : 0 < extraLf hn L) (X Y : Matrix (Fin n) (Fin p) ℝ) :
    (1 / extraLf hn L) * extraFrobNormSq (extraGradMat grad X - extraGradMat grad Y) ≤
      extraFrobInner (X - Y) (extraGradMat grad X - extraGradMat grad Y) := by
  rw [extraFrobNormSq_eq_row_norm_sq, extraFrobInner_row_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hA2 i
  have hLi_le : L i ≤ extraLf hn L := Finset.le_sup' L (Finset.mem_univ i)
  have hlip : ∀ u v, ‖grad i u - grad i v‖ ≤ extraLf hn L * ‖u - v‖ := fun u v =>
    le_trans (hi.2.2.2 u v) (mul_le_mul_of_nonneg_right hLi_le (norm_nonneg _))
  have hbh := extraBaillonHaddad hLf hi.2.1 hi.2.2.1 hlip (extraRow Y i) (extraRow X i)
  have hrow_diff : extraRow (X - Y) i = extraRow X i - extraRow Y i := by
    ext j; rfl
  have hgrad_diff : extraRow (extraGradMat grad X - extraGradMat grad Y) i =
      grad i (extraRow X i) - grad i (extraRow Y i) := by
    ext j; rfl
  rw [hrow_diff, hgrad_diff, real_inner_comm]
  exact hbh

private lemma extraGradMat_lipschitz {n p : ℕ} (hn : 0 < n)
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {L : Fin n → ℝ} (hA2 : extraAssump2 f grad L)
    (X Y : Matrix (Fin n) (Fin p) ℝ) :
    extraFrobNormSq (extraGradMat grad X - extraGradMat grad Y) ≤
      (extraLf hn L) ^ 2 * extraFrobNormSq (X - Y) := by
  rw [extraFrobNormSq_eq_row_norm_sq, extraFrobNormSq_eq_row_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hA2 i
  have hLi_le : L i ≤ extraLf hn L := Finset.le_sup' L (Finset.mem_univ i)
  have hLf_nn : 0 ≤ extraLf hn L := le_trans hi.1 hLi_le
  have h1 : ‖grad i (extraRow X i) - grad i (extraRow Y i)‖ ≤
      extraLf hn L * ‖extraRow X i - extraRow Y i‖ :=
    le_trans (hi.2.2.2 _ _) (mul_le_mul_of_nonneg_right hLi_le (norm_nonneg _))
  have h2 : ‖grad i (extraRow X i) - grad i (extraRow Y i)‖ ^ 2 ≤
      (extraLf hn L * ‖extraRow X i - extraRow Y i‖) ^ 2 := by
    nlinarith [norm_nonneg (grad i (extraRow X i) - grad i (extraRow Y i)),
      mul_nonneg hLf_nn (norm_nonneg (extraRow X i - extraRow Y i))]
  have hrow_diff : extraRow (X - Y) i = extraRow X i - extraRow Y i := by ext j; rfl
  have hgrad_diff : extraRow (extraGradMat grad X - extraGradMat grad Y) i =
      grad i (extraRow X i) - grad i (extraRow Y i) := by ext j; rfl
  rw [hrow_diff, hgrad_diff]
  nlinarith

-- ============================================================================
-- Helper lemmas for Proposition 2.1, Proposition 2.2, Lemma 3.1, Lemma 3.2
-- ============================================================================

private lemma extraConsensual_of_nullSpanOne {n p : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hnull : extraNullSpanOne M) {X : Matrix (Fin n) (Fin p) ℝ} (hMX : M * X = 0) :
    extraIsConsensual X := by
  intro i1 i2
  ext j
  have hcol : M.mulVec (fun i => X i j) = 0 := by
    ext r
    have hrc := congrFun (congrFun hMX r) j
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using hrc
  obtain ⟨c, hc⟩ := (hnull _).mp hcol
  have h1 := congrFun hc i1
  have h2 := congrFun hc i2
  simp [extraRow, h1, h2]

private lemma extraMul_const_eq_zero_of_mulVec_one {n p : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.mulVec (fun _ => 1) = 0) {X : Matrix (Fin n) (Fin p) ℝ}
    (hcons : extraIsConsensual X) :
    M * X = 0 := by
  ext r c
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨i0⟩ := hn
    have hcol : ∀ k : Fin n, X k c = X i0 c := fun k => by
      have := congrArg (fun y : EuclideanSpace ℝ (Fin p) => y c) (hcons k i0)
      simpa [extraRow] using this
    have hsum : (M * X) r c = (M.mulVec (fun _ => 1)) r * X i0 c := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_one, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcol k]
    rw [hsum, congrFun hM r]
    simp
  · exact (hn ⟨r⟩).elim

private lemma extraFBar_hasGradientAt {n p : ℕ} (_hn : 0 < n)
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hg : ∀ i x, HasGradientAt (f i) (grad i x) x) (x : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (extraFBar f) ((1 / (n : ℝ)) • ∑ i : Fin n, grad i x) x := by
  have hsum : HasGradientAt (fun y => ∑ i : Fin n, f i y) (∑ i : Fin n, grad i x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt (fun y => ∑ i : Fin n, f i y)
        (∑ i : Fin n, InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p)) (grad i x)) x :=
      HasFDerivAt.fun_sum fun i _ => (hg i x).hasFDerivAt
    simpa [map_sum] using h1
  have hsmul : HasGradientAt (fun y => (1 / (n : ℝ)) * ∑ i : Fin n, f i y)
      ((1 / (n : ℝ)) • ∑ i : Fin n, grad i x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := hsum.hasFDerivAt.const_mul (1 / (n : ℝ))
    simpa [map_smul] using h1
  exact hsmul

private lemma extraFBar_convex {n p : ℕ} (hn : 0 < n)
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (extraFBar f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold extraFBar
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum : ∑ i : Fin n, f i (a • x + b • y) ≤
      a * ∑ i : Fin n, f i x + b * ∑ i : Fin n, f i y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (hconv i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hinv : 0 ≤ (1 / (n : ℝ)) := by positivity
  simp only [smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hsum hinv]

-- ============================================================================
-- Proof of claim_1 (Proposition 2.1)
-- ============================================================================

private lemma extraEuclid_sum_apply {n p : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    (∑ i : Fin n, v i) j = ∑ i : Fin n, v i j := by
  have h := map_sum (WithLp.addEquiv 2 (Fin p → ℝ)) v Finset.univ
  have hj := congrFun h j
  simpa using hj

private lemma extra_prop21 : extraProp21 := by
  intro n p hn W hnull f grad hconv hg XStar hWX hgrad0 i0 x
  have hsub : (1 - W) * XStar = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← hWX, sub_self]
  have hcons : extraIsConsensual XStar := extraConsensual_of_nullSpanOne hnull hsub
  have hg0 : (1 / (n : ℝ)) • ∑ i : Fin n, grad i (extraRow XStar i0) = 0 := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    have hsum : (∑ i : Fin n, grad i (extraRow XStar i0)) j = 0 := by
      have heq : (∑ i : Fin n, grad i (extraRow XStar i0)) j =
          ∑ i : Fin n, extraGradMat grad XStar i j := by
        rw [extraEuclid_sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [extraGradMat]
        rw [hcons i0 i]
      rw [heq, hgrad0 j]
    simp [hsum]
  have hfo := extraConvex_first_order (extraFBar_convex hn hconv)
    (extraFBar_hasGradientAt hn hg) (extraRow XStar i0) x
  rw [hg0, inner_zero_left, add_zero] at hfo
  exact hfo

-- ============================================================================
-- Proof of claim_2 (Proposition 2.2)
-- ============================================================================

private lemma extra_prop22 : extraProp22 := by
  intro n hn W Wt hA1
  rcases hA1 with ⟨hWH, hWtH, hnullWtW, hWt1, hWtPD, hHalf, hWtW⟩
  have hIW_psd : (1 - W).PosSemidef := by
    have hsum : (((1 / 2 : ℝ) • (1 + W) - Wt) + (Wt - W)).PosSemidef := hHalf.add hWtW
    have heq : (1 - W : Matrix (Fin n) (Fin n) ℝ) =
        (2 : ℝ) • (((1 / 2 : ℝ) • (1 + W) - Wt) + (Wt - W)) := by
      ext i j; simp; ring
    rw [heq]
    exact hsum.smul (by norm_num)
  have h1W_pd : (1 + W).PosDef := by
    have hsum : ((1 / 2 : ℝ) • (1 + W)).PosDef := by
      have heq : (1 / 2 : ℝ) • (1 + W) = Wt + (((1 / 2 : ℝ) • (1 + W)) - Wt) := by abel
      rw [heq]
      exact hWtPD.add_posSemidef hHalf
    have heq2 : (1 + W : Matrix (Fin n) (Fin n) ℝ) = (2 : ℝ) • ((1 / 2 : ℝ) • (1 + W)) := by
      ext i j; simp; ring
    rw [heq2]
    exact hsum.smul (by norm_num)
  constructor
  · intro v
    constructor
    · intro hv
      have hdot0 : v ⬝ᵥ (1 - W).mulVec v = 0 := by rw [hv, dotProduct_zero]
      have h1 : 0 ≤ v ⬝ᵥ (((1 / 2 : ℝ) • (1 + W)) - Wt).mulVec v := by
        simpa [star_trivial] using hHalf.dotProduct_mulVec_nonneg v
      have h2 : 0 ≤ v ⬝ᵥ (Wt - W).mulVec v := by
        simpa [star_trivial] using hWtW.dotProduct_mulVec_nonneg v
      have hsum : v ⬝ᵥ (1 - W).mulVec v =
          2 * (v ⬝ᵥ (((1 / 2 : ℝ) • (1 + W)) - Wt).mulVec v + v ⬝ᵥ (Wt - W).mulVec v) := by
        have hmat : (1 - W : Matrix (Fin n) (Fin n) ℝ) =
            (2 : ℝ) • ((((1 / 2 : ℝ) • (1 + W)) - Wt) + (Wt - W)) := by
          ext i j; simp; ring
        rw [hmat, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add]
        simp [smul_eq_mul]
      have hdot_WtW : v ⬝ᵥ (Wt - W).mulVec v = 0 := by linarith
      have hmul_WtW : (Wt - W).mulVec v = 0 := extraPosSemidef_mulVec_eq_zero_of_dot hWtW hdot_WtW
      have hmul_WWt : (W - Wt).mulVec v = 0 := by
        have : W - Wt = -(Wt - W) := by abel
        rw [this, Matrix.neg_mulVec, hmul_WtW, neg_zero]
      exact (hnullWtW v).mp hmul_WWt
    · rintro ⟨c, rfl⟩
      have h1 : (W - Wt).mulVec (fun _ => c) = 0 := (hnullWtW _).mpr ⟨c, rfl⟩
      have h2 : (1 - Wt).mulVec (fun _ => c) = 0 := by
        have : (fun _ : Fin n => c) = c • (fun _ : Fin n => (1 : ℝ)) := by ext i; simp
        rw [this, Matrix.mulVec_smul, hWt1, smul_zero]
      have hmat : (1 - W : Matrix (Fin n) (Fin n) ℝ) = (1 - Wt) - (W - Wt) := by abel
      rw [hmat, Matrix.sub_mulVec, h2, h1, sub_zero]
  · intro μ ⟨v, hvne, hWv⟩
    have hvdot : 0 < v ⬝ᵥ v := by
      have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      refine lt_of_le_of_ne hnn (Ne.symm ?_)
      intro h0
      apply hvne
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (v k))).mp h0 i
        (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    have hpos : 0 < v ⬝ᵥ (1 + W).mulVec v := by
      simpa [star_trivial] using h1W_pd.dotProduct_mulVec_pos hvne
    have hnn : 0 ≤ v ⬝ᵥ (1 - W).mulVec v := by
      simpa [star_trivial] using hIW_psd.dotProduct_mulVec_nonneg v
    have h1 : v ⬝ᵥ (1 + W).mulVec v = (1 + μ) * (v ⬝ᵥ v) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hWv, dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    have h2 : v ⬝ᵥ (1 - W).mulVec v = (1 - μ) * (v ⬝ᵥ v) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hWv, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    rw [h1] at hpos
    rw [h2] at hnn
    constructor
    · nlinarith
    · nlinarith

-- ============================================================================
-- Proof of claim_3 (Lemma 3.1)
-- ============================================================================

private lemma extraPsdSqrt_null {n : ℕ} {W Wt U : Matrix (Fin n) (Fin n) ℝ}
    (hA1 : extraAssump1Core W Wt) (hU : extraIsPsdSqrt (Wt - W) U) :
    extraNullSpanOne U := by
  intro v
  rcases hU with ⟨hUH, _, hU2⟩
  have hUT : U.transpose = U := extraIsHermitian_transpose hUH
  constructor
  · intro hUv
    have h1 : (Wt - W).mulVec v = 0 := by
      rw [← hU2, ← Matrix.mulVec_mulVec, hUv, Matrix.mulVec_zero]
    have h2 : (W - Wt).mulVec v = 0 := by
      have : W - Wt = -(Wt - W) := by abel
      rw [this, Matrix.neg_mulVec, h1, neg_zero]
    exact (hA1.2.2.1 v).mp h2
  · intro hv
    have h2 : (W - Wt).mulVec v = 0 := (hA1.2.2.1 v).mpr hv
    have h1 : (Wt - W).mulVec v = 0 := by
      have : Wt - W = -(W - Wt) := by abel
      rw [this, Matrix.neg_mulVec, h2, neg_zero]
    have hdot : (U.mulVec v) ⬝ᵥ (U.mulVec v) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUT,
        Matrix.mulVec_mulVec, hU2, h1, zero_dotProduct]
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (U.mulVec v k))).mp
      hdot i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi

private lemma extraExists_preimage_sq {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsHermitian) (hnull : extraNullSpanOne U) (w : Fin n → ℝ)
    (horth : ∑ i : Fin n, w i = 0) :
    ∃ p : Fin n → ℝ, U.mulVec (U.mulVec p) = w := by
  set b := hU.eigenvectorBasis
  set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  let p : Fin n → ℝ :=
    ∑ i : Fin n,
      (if hU.eigenvalues i = 0 then 0 else inner ℝ (b i) x / (hU.eigenvalues i) ^ 2) •
        (b i).ofLp
  refine ⟨p, ?_⟩
  have hUp : U.mulVec p =
      ∑ i : Fin n,
        (if hU.eigenvalues i = 0 then 0 else inner ℝ (b i) x / hU.eigenvalues i) •
          (b i).ofLp := by
    simp only [p, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hU.mulVec_eigenvectorBasis i, smul_smul]
    by_cases hi : hU.eigenvalues i = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      congr 1
      field_simp [hi]
  have hU2p : U.mulVec (U.mulVec p) =
      ∑ i : Fin n,
        (if hU.eigenvalues i = 0 then 0 else inner ℝ (b i) x) • (b i).ofLp := by
    rw [hUp]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hU.mulVec_eigenvectorBasis i, smul_smul]
    by_cases hi : hU.eigenvalues i = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      congr 1
      field_simp [hi]
  have hzero_coeff : ∀ i : Fin n, hU.eigenvalues i = 0 → inner ℝ (b i) x = 0 := by
    intro i hi
    have hbi_null : U.mulVec (b i).ofLp = 0 := by
      rw [hU.mulVec_eigenvectorBasis i, hi, zero_smul]
    obtain ⟨c, hc⟩ := (hnull _).mp hbi_null
    rw [← extraDot_eq_inner]
    change (b i).ofLp ⬝ᵥ w = 0
    rw [hc]
    simp only [dotProduct, ← Finset.mul_sum, horth, mul_zero]
  rw [hU2p]
  have hsimp : ∑ i : Fin n, (if hU.eigenvalues i = 0 then 0 else inner ℝ (b i) x) • (b i).ofLp =
      ∑ i : Fin n, (inner ℝ (b i) x) • (b i).ofLp := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : hU.eigenvalues i = 0
    · simp [hi, hzero_coeff i hi]
    · simp [hi]
  rw [hsimp]
  ext k
  have hx : x = ∑ i : Fin n, (inner ℝ (b i) x) • b i := (b.sum_repr' x).symm
  have hxk := congrArg (fun y : EuclideanSpace ℝ (Fin n) => y k) hx
  simpa [x] using hxk.symm

private lemma extra_lemma31 : extraLemma31 := by
  intro n p hn W Wt U hA1 hU f grad L hA2 _ α hα XStar
  have hnullU : extraNullSpanOne U := extraPsdSqrt_null hA1 hU
  have hnullIW : extraNullSpanOne (1 - W) := (extra_prop22 n hn W Wt hA1).1
  have hU1 : U.mulVec (fun _ => 1) = 0 := (hnullU _).mpr ⟨1, rfl⟩
  have hUT : U.transpose = U := extraIsHermitian_transpose hU.1
  constructor
  · rintro ⟨hcons, hopt⟩
    have hUX : U * XStar = 0 := extraMul_const_eq_zero_of_mulVec_one hU1 hcons
    have hi0 : Fin n := ⟨0, hn⟩
    have hgrad_bar_zero : (1 / (n : ℝ)) • ∑ i : Fin n, grad i (extraRow XStar hi0) = 0 := by
      set g0 := (1 / (n : ℝ)) • ∑ i : Fin n, grad i (extraRow XStar hi0)
      have hg : ∀ z, HasGradientAt (extraFBar f) ((1 / (n : ℝ)) • ∑ i : Fin n, grad i z) z :=
        fun z => extraFBar_hasGradientAt hn (fun i y => (hA2 i).2.2.1 y) z
      have hderiv0 : HasDerivAt (fun s : ℝ => extraFBar f (extraRow XStar hi0 + s • g0))
          (inner ℝ g0 g0) 0 := by
        simpa [g0] using extraHasDerivAt_line hg (extraRow XStar hi0) g0 0
      have hmin1d : IsLocalMin (fun s : ℝ => extraFBar f (extraRow XStar hi0 + s • g0)) 0 :=
        Filter.Eventually.of_forall fun s => by simpa using hopt hi0 (extraRow XStar hi0 + s • g0)
      have hinner0 : inner ℝ g0 g0 = 0 := hmin1d.hasDerivAt_eq_zero hderiv0
      exact inner_self_eq_zero.mp hinner0
    have hsum_zero : ∀ j : Fin p, ∑ i : Fin n, (-(α • extraGradMat grad XStar)) i j = 0 := by
      intro j
      have hgj := congrArg (fun y : EuclideanSpace ℝ (Fin p) => y j) hgrad_bar_zero
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hgj
      rw [extraEuclid_sum_apply] at hgj
      have hn_ne : (1 / (n : ℝ)) ≠ 0 := by positivity
      have hs0 : ∑ i : Fin n, grad i (extraRow XStar hi0) j = 0 :=
        (mul_eq_zero.mp hgj).resolve_left hn_ne
      simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_neg_distrib,
        ← Finset.mul_sum, extraGradMat]
      have heq : ∑ i : Fin n, grad i (extraRow XStar i) j =
          ∑ i : Fin n, grad i (extraRow XStar hi0) j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcons i hi0]
      rw [heq, hs0, mul_zero, neg_zero]
    have hex : ∀ j : Fin p, ∃ v : Fin n → ℝ,
        U.mulVec (U.mulVec v) = fun i => (-(α • extraGradMat grad XStar)) i j :=
      fun j => extraExists_preimage_sq hU.1 hnullU _ (hsum_zero j)
    choose Pcol hPcol using hex
    let P : Matrix (Fin n) (Fin p) ℝ := fun i j => Pcol j i
    refine ⟨U * P, ⟨P, rfl⟩, ?_, hUX⟩
    have hU2P : U * (U * P) = -(α • extraGradMat grad XStar) := by
      ext i j
      have h := congrFun (hPcol j) i
      have hmul : (U * (U * P)) i j = U.mulVec (U.mulVec (Pcol j)) i := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rfl
      rw [hmul, h]
    rw [hU2P, neg_add_cancel]
  · rintro ⟨QStar, _, hUq, hUX⟩
    have hcons : extraIsConsensual XStar := extraConsensual_of_nullSpanOne hnullU hUX
    have hIWX : (1 - W) * XStar = 0 :=
      extraMul_const_eq_zero_of_mulVec_one ((hnullIW _).mpr ⟨1, rfl⟩) hcons
    have hWX : XStar = W * XStar := by
      have : XStar - W * XStar = 0 := by simpa [Matrix.sub_mul, Matrix.one_mul] using hIWX
      exact sub_eq_zero.mp this
    have hgrad0 : ∀ j : Fin p, ∑ i : Fin n, extraGradMat grad XStar i j = 0 := by
      intro j
      have h1 : ∑ i : Fin n, (U * QStar + α • extraGradMat grad XStar) i j = 0 := by
        rw [hUq]; simp
      have hUq_sum : ∑ i : Fin n, (U * QStar) i j = 0 := by
        have hdot : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ U.mulVec (fun k => QStar k j) = 0 := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUT, hU1, zero_dotProduct]
        simpa [dotProduct, Matrix.mulVec, Matrix.mul_apply] using hdot
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum] at h1
      rw [hUq_sum, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left hα.ne'
    refine ⟨hcons, extra_prop21 n p hn W hnullIW f grad
      (fun i => (hA2 i).2.1) (fun i x => (hA2 i).2.2.1 x) XStar hWX hgrad0⟩

-- ============================================================================
-- Proof of claim_4 (Lemma 3.2)
-- ============================================================================

private lemma extraTelescoping {n p : ℕ} {W Wt : Matrix (Fin n) (Fin n) ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {α : ℝ} {x : ℕ → Matrix (Fin n) (Fin p) ℝ} (hiter : extraIter W Wt grad α x) :
    ∀ k : ℕ,
      x (k + 1) =
        Wt * x k - ∑ t ∈ Finset.range (k + 1), (Wt - W) * x t -
          α • extraGradMat grad (x k) := by
  intro k
  induction k with
  | zero =>
    rw [hiter.1, Finset.range_one, Finset.sum_singleton]
    rw [Matrix.sub_mul]
    abel
  | succ k ih =>
    have hstep := hiter.2 k
    rw [Finset.sum_range_succ]
    have hsub : x (k + 2) - x (k + 1) =
        W * x (k + 1) - Wt * x k - α • extraGradMat grad (x (k + 1)) +
          α • extraGradMat grad (x k) := by
      rw [hstep, Matrix.add_mul, Matrix.one_mul, smul_sub]
      abel
    have hcomb : x (k + 2) =
        (x (k + 2) - x (k + 1)) + x (k + 1) := by abel
    rw [hcomb, hsub, ih, Matrix.sub_mul]
    abel

private lemma extraQ_succ {n p : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (x : ℕ → Matrix (Fin n) (Fin p) ℝ) (k : ℕ) :
    extraQ U x (k + 1) = extraQ U x k + U * x (k + 1) := by
  unfold extraQ
  rw [Finset.sum_range_succ]

private lemma extraU_mul_Q {n p : ℕ} {W Wt U : Matrix (Fin n) (Fin n) ℝ}
    (hU : extraIsPsdSqrt (Wt - W) U) (x : ℕ → Matrix (Fin n) (Fin p) ℝ) (k : ℕ) :
    U * extraQ U x k = ∑ t ∈ Finset.range (k + 1), (Wt - W) * x t := by
  unfold extraQ
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Matrix.mul_assoc, hU.2.2]

private lemma extraRecursion_raw {n p : ℕ} {W Wt U : Matrix (Fin n) (Fin n) ℝ}
    (hU : extraIsPsdSqrt (Wt - W) U)
    {grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {α : ℝ} {x : ℕ → Matrix (Fin n) (Fin p) ℝ} (hiter : extraIter W Wt grad α x) (k : ℕ) :
    (1 + W - (2 : ℝ) • Wt) * x (k + 1) + Wt * (x (k + 1) - x k) =
      -(U * extraQ U x (k + 1)) - α • extraGradMat grad (x k) := by
  have htel := extraTelescoping hiter k
  have hUQ : U * extraQ U x (k + 1) =
      ∑ t ∈ Finset.range (k + 1), (Wt - W) * x t + (Wt - W) * x (k + 1) := by
    rw [extraU_mul_Q hU x (k + 1), Finset.sum_range_succ]
  have hLHS : (1 + W - (2 : ℝ) • Wt) * x (k + 1) + Wt * (x (k + 1) - x k) =
      x (k + 1) - Wt * x k - (Wt - W) * x (k + 1) := by
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, two_smul]
    abel
  rw [hLHS, hUQ, htel]
  abel

private lemma extra_lemma32 : extraLemma32 := by
  intro n p hn W Wt U hA1 hU grad α _ x hiter XStar QStar hopt k
  have hraw := extraRecursion_raw hU hiter k
  have hnullU : extraNullSpanOne U := extraPsdSqrt_null hA1 hU
  have hcons : extraIsConsensual XStar := extraConsensual_of_nullSpanOne hnullU hopt.2.2
  have hnullIW : extraNullSpanOne (1 - W) := (extra_prop22 n hn W Wt hA1).1
  have hIW1 : (1 - W).mulVec (fun _ => 1) = 0 := (hnullIW _).mpr ⟨1, rfl⟩
  have hWt1 : (1 - Wt).mulVec (fun _ => 1) = 0 := hA1.2.2.2.1
  have hM1 : (1 + W - (2 : ℝ) • Wt).mulVec (fun _ => 1) = 0 := by
    have hmat : (1 + W - (2 : ℝ) • Wt : Matrix (Fin n) (Fin n) ℝ) =
        (2 : ℝ) • (1 - Wt) - (1 - W) := by
      ext i j; simp; ring
    rw [hmat, Matrix.sub_mulVec, Matrix.smul_mulVec, hWt1, hIW1, smul_zero, sub_zero]
  have hMXStar : (1 + W - (2 : ℝ) • Wt) * XStar = 0 :=
    extraMul_const_eq_zero_of_mulVec_one hM1 hcons
  have hopt_eq : U * QStar + α • extraGradMat grad XStar = 0 := hopt.2.1
  rw [Matrix.mul_sub, hMXStar, sub_zero, hraw, Matrix.mul_sub, smul_sub]
  have hadd : -(U * extraQ U x (k + 1)) - α • extraGradMat grad (x k) +
      (U * QStar + α • extraGradMat grad XStar) =
      -(U * extraQ U x (k + 1) - U * QStar) -
        (α • extraGradMat grad (x k) - α • extraGradMat grad XStar) := by abel
  rw [← hadd, hopt_eq, add_zero]

-- ============================================================================

-- ============================================================================
-- Proof of claim_1 (Theorem 3.3)
-- ============================================================================

private lemma extraContraction_step {n p : ℕ} (hn : 0 < n)
    {W Wt U : Matrix (Fin n) (Fin n) ℝ} (hA1 : extraAssump1Core W Wt)
    (hU : extraIsPsdSqrt (Wt - W) U)
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {L : Fin n → ℝ} (hA2 : extraAssump2 f grad L)
    {α : ℝ} (hα : 0 < α)
    {x : ℕ → Matrix (Fin n) (Fin p) ℝ} (hiter : extraIter W Wt grad α x)
    {XStar QStar : Matrix (Fin n) (Fin p) ℝ} (hopt : extraOptPair U grad α XStar QStar)
    (k : ℕ) :
    extraZNormSq Wt (extraQ U x k - QStar) (x k - XStar) -
      extraZNormSq Wt (extraQ U x (k + 1) - QStar) (x (k + 1) - XStar) ≥
      (1 - α * extraLf hn L / (2 * extraMinEig hn Wt hA1.2.1)) *
        extraZNormSq Wt (extraQ U x k - extraQ U x (k + 1)) (x k - x (k + 1)) := by
  have hlmin_pos : 0 < extraMinEig hn Wt hA1.2.1 := extraMinEig_pos hn hA1.2.2.2.2.1
  have hLf_nn : 0 ≤ extraLf hn L :=
    le_trans (hA2 ⟨0, hn⟩).1 (Finset.le_sup' L (Finset.mem_univ ⟨0, hn⟩))
  have hrec := extra_lemma32 n p hn W Wt U hA1 hU grad α hα x hiter XStar QStar hopt k
  -- Substitute recursion for α • (∇f(x k) - ∇f(XStar))
  have hgrad_eq : α • (extraGradMat grad (x k) - extraGradMat grad XStar) =
      U * (QStar - extraQ U x (k + 1)) + Wt * (x k - x (k + 1)) -
        (1 + W - (2 : ℝ) • Wt) * (x (k + 1) - XStar) := by
    have h1' : -(U * (extraQ U x (k + 1) - QStar)) = U * (QStar - extraQ U x (k + 1)) := by
      rw [Matrix.mul_sub, Matrix.mul_sub]; abel
    have h2' : -(Wt * (x (k + 1) - x k)) = Wt * (x k - x (k + 1)) := by
      rw [Matrix.mul_sub, Matrix.mul_sub]; abel
    have h3' : α • (extraGradMat grad (x k) - extraGradMat grad XStar) =
        -(U * (extraQ U x (k + 1) - QStar)) -
          ((1 + W - (2 : ℝ) • Wt) * (x (k + 1) - XStar) + Wt * (x (k + 1) - x k)) := by
      rw [hrec]; abel
    rw [h3', h1', ← h2']; abel
  -- Evaluate the inner product terms
  have hterm1 : extraFrobInner (x (k + 1) - XStar) (U * (QStar - extraQ U x (k + 1))) =
      extraFrobInner (extraQ U x (k + 1) - extraQ U x k) (QStar - extraQ U x (k + 1)) := by
    rw [← extraFrobInner_mul_herm hU.1, Matrix.mul_sub, hopt.2.2, sub_zero]
    have hqdiff : extraQ U x (k + 1) - extraQ U x k = U * x (k + 1) := by
      rw [extraQ_succ]; abel
    rw [hqdiff]
  have hterm2 : extraFrobInner (x (k + 1) - XStar) (Wt * (x k - x (k + 1))) =
      extraFrobInner (x (k + 1) - x k) (Wt * (XStar - x (k + 1))) := by
    rw [extraFrobInner_comm, ← extraFrobInner_mul_herm hA1.2.1]
    have h1' : x k - x (k + 1) = -(x (k + 1) - x k) := by abel
    have h2' : x (k + 1) - XStar = -(XStar - x (k + 1)) := by abel
    rw [h1', h2', Matrix.mul_neg, extraFrobInner_neg_left, extraFrobInner_neg_right, neg_neg,
      extraFrobInner_mul_herm hA1.2.1]
  have hterm3 : 0 ≤ extraQuadForm (1 + W - (2 : ℝ) • Wt) (x (k + 1) - XStar) := by
    have hpsd : (1 + W - (2 : ℝ) • Wt).PosSemidef := by
      have heq : (1 + W - (2 : ℝ) • Wt : Matrix (Fin n) (Fin n) ℝ) =
          (2 : ℝ) • (((1 / 2 : ℝ) • (1 + W)) - Wt) := by
        ext i j; simp; ring
      rw [heq]
      exact hA1.2.2.2.2.2.1.smul (by norm_num)
    exact extraPosSemidef_quadForm_nonneg hpsd _
  -- Three-point identities for Q and X
  have h3q : 2 * extraFrobInner (extraQ U x (k + 1) - extraQ U x k) (QStar - extraQ U x (k + 1)) =
      extraFrobNormSq (extraQ U x k - QStar) - extraFrobNormSq (extraQ U x (k + 1) - QStar) -
      extraFrobNormSq (extraQ U x k - extraQ U x (k + 1)) := by
    have h := extraQuadForm_three_point (Matrix.isHermitian_one (n := Fin n) (α := ℝ))
      (extraQ U x k) (extraQ U x (k + 1)) QStar
    simpa [extraQuadForm_one, Matrix.one_mul] using h
  have h3x : 2 * extraFrobInner (x (k + 1) - x k) (Wt * (XStar - x (k + 1))) =
      extraQuadForm Wt (x k - XStar) - extraQuadForm Wt (x (k + 1) - XStar) -
      extraQuadForm Wt (x k - x (k + 1)) :=
    extraQuadForm_three_point hA1.2.1 (x k) (x (k + 1)) XStar
  have hexp : extraFrobInner (x (k + 1) - XStar)
      (α • (extraGradMat grad (x k) - extraGradMat grad XStar)) =
      extraFrobInner (extraQ U x (k + 1) - extraQ U x k) (QStar - extraQ U x (k + 1)) +
      extraFrobInner (x (k + 1) - x k) (Wt * (XStar - x (k + 1))) -
      extraQuadForm (1 + W - (2 : ℝ) • Wt) (x (k + 1) - XStar) := by
    rw [hgrad_eq, extraFrobInner_sub_right, extraFrobInner_add_right, hterm1, hterm2,
      extraQuadForm_eq_frobInner]
  -- Combine into z-norm difference (handling both L_f = 0 and L_f > 0)
  have hcomb : 0 ≤
      extraZNormSq Wt (extraQ U x k - QStar) (x k - XStar) -
      extraZNormSq Wt (extraQ U x (k + 1) - QStar) (x (k + 1) - XStar) -
      extraZNormSq Wt (extraQ U x k - extraQ U x (k + 1)) (x k - x (k + 1)) +
      (α * extraLf hn L / 2) * extraFrobNormSq (x k - x (k + 1)) := by
    rcases eq_or_lt_of_le hLf_nn with hLf_zero | hLf_pos
    · have hlip := extraGradMat_lipschitz hn hA2 (x k) XStar
      rw [← hLf_zero] at hlip
      have hgrad_sq0 : extraFrobNormSq (extraGradMat grad (x k) - extraGradMat grad XStar) = 0 :=
        le_antisymm (by linarith) (extraFrobNormSq_nonneg _)
      have hgrad_zero : extraGradMat grad (x k) - extraGradMat grad XStar = 0 := by
        ext i j
        have hsum := extraFrobNormSq_eq_sum_sq (extraGradMat grad (x k) - extraGradMat grad XStar)
        rw [hgrad_sq0] at hsum
        have hi : ∑ j' : Fin p,
            ((extraGradMat grad (x k) - extraGradMat grad XStar) i j') ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
            Finset.sum_nonneg fun j' _ => sq_nonneg _).mp hsum.symm i (Finset.mem_univ i)
        have hij : ((extraGradMat grad (x k) - extraGradMat grad XStar) i j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp hij
      have hinner0 : extraFrobInner (x (k + 1) - XStar)
          (α • (extraGradMat grad (x k) - extraGradMat grad XStar)) = 0 := by
        rw [hgrad_zero, smul_zero, extraFrobInner_eq_sum]
        simp
      rw [← hLf_zero]
      unfold extraZNormSq
      linarith [hexp, hinner0, h3q, h3x, hterm3]
    · have hcoco := extraSmooth_cocoercive_mat hn hA2 hLf_pos (x k) XStar
      have h1 : (2 * α / extraLf hn L) *
          extraFrobNormSq (extraGradMat grad (x k) - extraGradMat grad XStar) ≤
          2 * extraFrobInner (x k - XStar)
            (α • (extraGradMat grad (x k) - extraGradMat grad XStar)) := by
        rw [extraFrobInner_smul_right]
        have := mul_le_mul_of_nonneg_left hcoco (by positivity : 0 ≤ 2 * α)
        linarith [show 2 * α * (1 / extraLf hn L *
          extraFrobNormSq (extraGradMat grad (x k) - extraGradMat grad XStar)) =
          2 * α / extraLf hn L *
            extraFrobNormSq (extraGradMat grad (x k) - extraGradMat grad XStar) by ring]
      have hsplit : x k - XStar = (x (k + 1) - XStar) + (x k - x (k + 1)) := by abel
      rw [hsplit, extraFrobInner_add_left] at h1
      have hyoung : 2 * extraFrobInner (x k - x (k + 1))
          (α • (extraGradMat grad (x k) - extraGradMat grad XStar)) ≤
          (α * extraLf hn L / 2) * extraFrobNormSq (x k - x (k + 1)) +
          (2 * α / extraLf hn L) *
            extraFrobNormSq (extraGradMat grad (x k) - extraGradMat grad XStar) := by
        rw [extraFrobInner_smul_right]
        have hy := extraFrobInner_le_young (x k - x (k + 1))
          (extraGradMat grad (x k) - extraGradMat grad XStar)
          (t := extraLf hn L / 2) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hy hα.le
        have h1' : α * (extraLf hn L / 2 * extraFrobNormSq (x k - x (k + 1)) +
            1 / (extraLf hn L / 2) *
              extraFrobNormSq (extraGradMat grad (x k) - extraGradMat grad XStar)) =
            α * extraLf hn L / 2 * extraFrobNormSq (x k - x (k + 1)) +
            2 * α / extraLf hn L *
              extraFrobNormSq (extraGradMat grad (x k) - extraGradMat grad XStar) := by
          field_simp [hLf_pos.ne']
        linarith
      unfold extraZNormSq
      linarith [h1, hexp, hyoung, h3q, h3x, hterm3]
  -- Bound (α * Lf / 2) * ‖x k - x (k+1)‖_F^2 ≤ (α * Lf / (2 * λ_min)) * ‖z k - z (k+1)‖_G^2
  have hmin := extraMinEig_le_quadForm hn hA1.2.1 (x k - x (k + 1))
  have hq_nn : 0 ≤ extraFrobNormSq (extraQ U x k - extraQ U x (k + 1)) := extraFrobNormSq_nonneg _
  have hratio_nn : 0 ≤ α * extraLf hn L / (2 * extraMinEig hn Wt hA1.2.1) := by positivity
  have hbound : (α * extraLf hn L / 2) * extraFrobNormSq (x k - x (k + 1)) ≤
      (α * extraLf hn L / (2 * extraMinEig hn Wt hA1.2.1)) *
        extraZNormSq Wt (extraQ U x k - extraQ U x (k + 1)) (x k - x (k + 1)) := by
    unfold extraZNormSq
    have hle1 : (α * extraLf hn L / 2) * extraFrobNormSq (x k - x (k + 1)) =
        (α * extraLf hn L / (2 * extraMinEig hn Wt hA1.2.1)) *
          (extraMinEig hn Wt hA1.2.1 * extraFrobNormSq (x k - x (k + 1))) := by
      field_simp [hlmin_pos.ne']
    rw [hle1]
    exact mul_le_mul_of_nonneg_left (by linarith) hratio_nn
  linarith

private lemma extraZNormSq_nonneg {n p : ℕ} {Wt : Matrix (Fin n) (Fin n) ℝ}
    (hWt : Wt.PosSemidef) (Q X : Matrix (Fin n) (Fin p) ℝ) :
    0 ≤ extraZNormSq Wt Q X :=
  add_nonneg (extraFrobNormSq_nonneg Q) (extraPosSemidef_quadForm_nonneg hWt X)

private lemma extraTendsto_of_zNormSq_zero {n p : ℕ} (hn : 0 < n)
    {Wt : Matrix (Fin n) (Fin n) ℝ} (hWt : Wt.PosDef)
    {q : ℕ → Matrix (Fin n) (Fin p) ℝ} {x : ℕ → Matrix (Fin n) (Fin p) ℝ}
    {QStar XStar : Matrix (Fin n) (Fin p) ℝ}
    (hlim : Filter.Tendsto (fun k => extraZNormSq Wt (q k - QStar) (x k - XStar))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => (q k, x k)) Filter.atTop (nhds (QStar, XStar)) := by
  have hlmin_pos : 0 < extraMinEig hn Wt hWt.isHermitian := extraMinEig_pos hn hWt
  have hq_entry : ∀ i j, Filter.Tendsto (fun k => q k i j) Filter.atTop (nhds (QStar i j)) := by
    intro i j
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk => ?_⟩
    have hzk := hN k hk
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (extraZNormSq_nonneg hWt.posSemidef _ _)] at hzk
    have hsq : (q k i j - QStar i j) ^ 2 ≤ extraZNormSq Wt (q k - QStar) (x k - XStar) := by
      unfold extraZNormSq
      have h1 : (q k i j - QStar i j) ^ 2 ≤ extraFrobNormSq (q k - QStar) := by
        rw [extraFrobNormSq_eq_sum_sq]
        have hinner : (q k i j - QStar i j) ^ 2 ≤ ∑ j' : Fin p, ((q k - QStar) i j') ^ 2 :=
          Finset.single_le_sum (f := fun j' => ((q k - QStar) i j') ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have houter : ∑ j' : Fin p, ((q k - QStar) i j') ^ 2 ≤
            ∑ i' : Fin n, ∑ j' : Fin p, ((q k - QStar) i' j') ^ 2 :=
          Finset.single_le_sum (f := fun i' => ∑ j' : Fin p, ((q k - QStar) i' j') ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        linarith
      linarith [extraPosSemidef_quadForm_nonneg hWt.posSemidef (x k - XStar)]
    rw [Real.dist_eq]
    have hlt : (q k i j - QStar i j) ^ 2 < ε ^ 2 := lt_of_le_of_lt hsq hzk
    nlinarith [sq_abs (q k i j - QStar i j), abs_nonneg (q k i j - QStar i j)]
  have hx_entry : ∀ i j, Filter.Tendsto (fun k => x k i j) Filter.atTop (nhds (XStar i j)) := by
    intro i j
    rw [Metric.tendsto_atTop] at hlim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlim (extraMinEig hn Wt hWt.isHermitian * ε ^ 2) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    have hzk := hN k hk
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (extraZNormSq_nonneg hWt.posSemidef _ _)] at hzk
    have hsq : extraMinEig hn Wt hWt.isHermitian * (x k i j - XStar i j) ^ 2 ≤
        extraZNormSq Wt (q k - QStar) (x k - XStar) := by
      unfold extraZNormSq
      have h1 : (x k i j - XStar i j) ^ 2 ≤ extraFrobNormSq (x k - XStar) := by
        rw [extraFrobNormSq_eq_sum_sq]
        have hinner : (x k i j - XStar i j) ^ 2 ≤ ∑ j' : Fin p, ((x k - XStar) i j') ^ 2 :=
          Finset.single_le_sum (f := fun j' => ((x k - XStar) i j') ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have houter : ∑ j' : Fin p, ((x k - XStar) i j') ^ 2 ≤
            ∑ i' : Fin n, ∑ j' : Fin p, ((x k - XStar) i' j') ^ 2 :=
          Finset.single_le_sum (f := fun i' => ∑ j' : Fin p, ((x k - XStar) i' j') ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        linarith
      have h2 := extraMinEig_le_quadForm hn hWt.isHermitian (x k - XStar)
      have h3 := mul_le_mul_of_nonneg_left h1 hlmin_pos.le
      linarith [extraFrobNormSq_nonneg (q k - QStar)]
    rw [Real.dist_eq]
    have hlt : (x k i j - XStar i j) ^ 2 < ε ^ 2 := by nlinarith
    nlinarith [sq_abs (x k i j - XStar i j), abs_nonneg (x k i j - XStar i j)]
  exact Filter.Tendsto.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hq_entry i j)
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hx_entry i j)

private lemma extraGradMat_continuous {n p : ℕ} (_hn : 0 < n)
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {grad : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {L : Fin n → ℝ} (hA2 : extraAssump2 f grad L) :
    Continuous (extraGradMat grad) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hcont_i : Continuous (grad i) := by
    rw [Metric.continuous_iff]
    intro u ε hε
    have hLi := (hA2 i).1
    refine ⟨ε / (L i + 1), div_pos hε (by linarith), fun v hv => ?_⟩
    rw [dist_eq_norm] at hv ⊢
    calc ‖grad i v - grad i u‖ ≤ L i * ‖v - u‖ := (hA2 i).2.2.2 v u
      _ ≤ (L i + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L i + 1) * (ε / (L i + 1)) := mul_lt_mul_of_pos_left hv (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hrow_cont : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ => extraRow X i) := by
    have h1 : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ => fun j' : Fin p => X i j') :=
      continuous_pi fun j' => (continuous_apply j').comp (continuous_apply i)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin p => ℝ)).comp h1
  have hcomp : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ => grad i (extraRow X i)) :=
    hcont_i.comp hrow_cont
  exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin p => ℝ))).comp hcomp

private lemma extraContinuous_sum {X ι : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma extraContinuous_zNormSq {n p : ℕ} (Wt : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun z : Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ =>
      extraZNormSq Wt z.1 z.2) := by
  have h1 : Continuous (fun Q : Matrix (Fin n) (Fin p) ℝ => extraFrobNormSq Q) := by
    simp only [extraFrobNormSq_eq_sum_sq]
    exact extraContinuous_sum _ _ fun i _ => extraContinuous_sum _ _ fun j _ =>
      (((continuous_apply j).comp (continuous_apply i)).pow 2)
  have h2 : Continuous (fun X : Matrix (Fin n) (Fin p) ℝ => extraQuadForm Wt X) := by
    simp only [extraQuadForm_eq_frobInner, extraFrobInner_eq_sum, Matrix.mul_apply]
    have hentry : ∀ (i : Fin n) (j : Fin p),
        Continuous (fun X : Matrix (Fin n) (Fin p) ℝ => X i j) := fun i j =>
      (continuous_apply j).comp (continuous_apply i)
    exact extraContinuous_sum _ _ fun i _ => extraContinuous_sum _ _ fun j _ =>
      (hentry i j).mul
        (extraContinuous_sum _ _ fun k _ => continuous_const.mul (hentry k j))
  exact (h1.comp continuous_fst).add (h2.comp continuous_snd)


theorem prove_claim_1 : claim_1 := by
  intro n p hn _hp G W Wt U hA1Full hU f grad L hA2 hA3 α hα hα_ub x hiter
  have hA1 : extraAssump1Core W Wt := hA1Full.2.2
  have hcontr : ∀ (XStar QStar : Matrix (Fin n) (Fin p) ℝ),
      extraOptPair U grad α XStar QStar →
      ∀ k : ℕ,
        extraZNormSq Wt (extraQ U x k - QStar) (x k - XStar) -
          extraZNormSq Wt (extraQ U x (k + 1) - QStar) (x (k + 1) - XStar) ≥
          (1 - α * extraLf hn L / (2 * extraMinEig hn Wt hA1.2.1)) *
            extraZNormSq Wt (extraQ U x k - extraQ U x (k + 1)) (x k - x (k + 1)) :=
    fun XStar QStar hopt k => extraContraction_step hn hA1 hU hA2 hα hiter hopt k
  refine ⟨hcontr, ?_⟩
  -- Existence of an optimal pair (X0, Q0)
  obtain ⟨x0, hx0⟩ := hA3
  let X0 : Matrix (Fin n) (Fin p) ℝ := extraConstMat x0
  have hX0_cons : extraIsConsensual X0 := fun i j => by ext k; rfl
  have hX0_opt : ∀ i : Fin n, extraIsOptimal f (extraRow X0 i) := fun i => by
    have : extraRow X0 i = x0 := by ext k; rfl
    rw [this]; exact hx0
  obtain ⟨Q0, hopt0⟩ :=
    (extra_lemma31 n p hn W Wt U hA1 hU f grad L hA2 ⟨x0, hx0⟩ α hα X0).mp ⟨hX0_cons, hX0_opt⟩
  -- Positive contraction constant ζ > 0
  have hlmin_pos : 0 < extraMinEig hn Wt hA1.2.1 := extraMinEig_pos hn hA1.2.2.2.2.1
  set ζ := 1 - α * extraLf hn L / (2 * extraMinEig hn Wt hA1.2.1)
  have hζ_pos : 0 < ζ := by
    dsimp only [ζ]
    have h2 : α * extraLf hn L / (2 * extraMinEig hn Wt hA1.2.1) < 1 :=
      (div_lt_one (by positivity)).mpr hα_ub
    linarith
  -- Monotonicity of distance to (Q0, X0) and boundedness of (Q k, X k)
  let d0 : ℕ → ℝ := fun k => extraZNormSq Wt (extraQ U x k - Q0) (x k - X0)
  let s : ℕ → ℝ := fun k => extraZNormSq Wt (extraQ U x k - extraQ U x (k + 1)) (x k - x (k + 1))
  have hd0_anti : ∀ k, d0 (k + 1) ≤ d0 k := fun k => by
    have hc := hcontr X0 Q0 hopt0 k
    have hs_nn : 0 ≤ s k := extraZNormSq_nonneg hA1.2.2.2.2.1.posSemidef _ _
    dsimp only [d0, s, ζ] at *
    linarith [mul_nonneg hζ_pos.le hs_nn]
  have hd0_le0 : ∀ k, d0 k ≤ d0 0 := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_trans (hd0_anti k) ih
  -- Summability of s k implies s k → 0
  have hs_sum_le : ∀ N, ∑ k ∈ Finset.range N, s k ≤ d0 0 / ζ := by
    intro N
    have h1 : ζ * ∑ k ∈ Finset.range N, s k ≤ d0 0 - d0 N := by
      rw [Finset.mul_sum]
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have hc := hcontr X0 Q0 hopt0 N
        dsimp only [d0, s, ζ] at *
        linarith
    have hdN_nn : 0 ≤ d0 N := extraZNormSq_nonneg hA1.2.2.2.2.1.posSemidef _ _
    exact (le_div_iff₀ hζ_pos).mpr (by linarith)
  have hs_summable : Summable s :=
    summable_of_sum_range_le (fun k => extraZNormSq_nonneg hA1.2.2.2.2.1.posSemidef _ _) hs_sum_le
  have hs_zero : Filter.Tendsto s Filter.atTop (nhds 0) := hs_summable.tendsto_atTop_zero
  -- Hence (q k - q (k+1), x k - x (k+1)) → (0, 0)
  have hdiff_zero : Filter.Tendsto
      (fun k => (extraQ U x k - extraQ U x (k + 1), x k - x (k + 1)))
      Filter.atTop (nhds (0, 0)) := by
    have h := extraTendsto_of_zNormSq_zero hn hA1.2.2.2.2.1
      (q := fun k => extraQ U x k - extraQ U x (k + 1))
      (x := fun k => x k - x (k + 1)) (QStar := 0) (XStar := 0)
    exact h (by simpa [s, sub_zero] using hs_zero)
  -- (q k, x k) lies in a compact box
  let R : ℝ := Real.sqrt (d0 0) + Real.sqrt (d0 0 / extraMinEig hn Wt hA1.2.1) + 1
  let Kset : Set (Matrix (Fin n) (Fin p) ℝ × Matrix (Fin n) (Fin p) ℝ) :=
    (Set.pi Set.univ fun i => Set.pi Set.univ fun j => Set.Icc (Q0 i j - R) (Q0 i j + R)) ×ˢ
    (Set.pi Set.univ fun i => Set.pi Set.univ fun j => Set.Icc (X0 i j - R) (X0 i j + R))
  have hK_compact : IsCompact Kset :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  have hmem_K : ∀ k, (extraQ U x k, x k) ∈ Kset := by
    intro k
    have hdk : d0 k ≤ d0 0 := hd0_le0 k
    have hd0_nn : 0 ≤ d0 0 := extraZNormSq_nonneg hA1.2.2.2.2.1.posSemidef _ _
    constructor
    · intro i _ j _
      have hsq : (extraQ U x k i j - Q0 i j) ^ 2 ≤ d0 0 := by
        have h1 : (extraQ U x k i j - Q0 i j) ^ 2 ≤ extraFrobNormSq (extraQ U x k - Q0) := by
          rw [extraFrobNormSq_eq_sum_sq]
          have a1 : (extraQ U x k i j - Q0 i j) ^ 2 ≤
              ∑ j' : Fin p, ((extraQ U x k - Q0) i j') ^ 2 :=
            Finset.single_le_sum (f := fun j' => ((extraQ U x k - Q0) i j') ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
          have a2 : ∑ j' : Fin p, ((extraQ U x k - Q0) i j') ^ 2 ≤
              ∑ i' : Fin n, ∑ j' : Fin p, ((extraQ U x k - Q0) i' j') ^ 2 :=
            Finset.single_le_sum (f := fun i' => ∑ j' : Fin p, ((extraQ U x k - Q0) i' j') ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          linarith
        have h2 : extraFrobNormSq (extraQ U x k - Q0) ≤ d0 k := by
          dsimp only [d0, extraZNormSq]
          linarith [extraPosSemidef_quadForm_nonneg hA1.2.2.2.2.1.posSemidef (x k - X0)]
        linarith
      have habs : |extraQ U x k i j - Q0 i j| ≤ R := by
        have hsr : |extraQ U x k i j - Q0 i j| ≤ Real.sqrt (d0 0) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
        have hsr2 : 0 ≤ Real.sqrt (d0 0 / extraMinEig hn Wt hA1.2.1) := Real.sqrt_nonneg _
        dsimp only [R]; linarith
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    · intro i _ j _
      have hsq : (x k i j - X0 i j) ^ 2 ≤ d0 0 / extraMinEig hn Wt hA1.2.1 := by
        have h1 : (x k i j - X0 i j) ^ 2 ≤ extraFrobNormSq (x k - X0) := by
          rw [extraFrobNormSq_eq_sum_sq]
          have a1 : (x k i j - X0 i j) ^ 2 ≤ ∑ j' : Fin p, ((x k - X0) i j') ^ 2 :=
            Finset.single_le_sum (f := fun j' => ((x k - X0) i j') ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
          have a2 : ∑ j' : Fin p, ((x k - X0) i j') ^ 2 ≤
              ∑ i' : Fin n, ∑ j' : Fin p, ((x k - X0) i' j') ^ 2 :=
            Finset.single_le_sum (f := fun i' => ∑ j' : Fin p, ((x k - X0) i' j') ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          linarith
        have h2 := extraMinEig_le_quadForm hn hA1.2.1 (x k - X0)
        have h3 : extraQuadForm Wt (x k - X0) ≤ d0 k := by
          dsimp only [d0, extraZNormSq]
          linarith [extraFrobNormSq_nonneg (extraQ U x k - Q0)]
        have h4 : extraMinEig hn Wt hA1.2.1 * (x k i j - X0 i j) ^ 2 ≤ d0 0 := by
          nlinarith
        exact (le_div_iff₀ hlmin_pos).mpr (by linarith)
      have habs : |x k i j - X0 i j| ≤ R := by
        have hsr : |x k i j - X0 i j| ≤ Real.sqrt (d0 0 / extraMinEig hn Wt hA1.2.1) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
        have hsr1 : 0 ≤ Real.sqrt (d0 0) := Real.sqrt_nonneg _
        dsimp only [R]; linarith
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  -- Extract convergent subsequence (Q (φ j), X (φ j)) → (QHat, XHat)
  haveI : FirstCountableTopology (Matrix (Fin n) (Fin p) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin p → ℝ))
  obtain ⟨⟨QHat, XHat⟩, _, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hmem_K
  have hQ_sub : Filter.Tendsto (fun j => extraQ U x (φ j)) Filter.atTop (nhds QHat) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hX_sub : Filter.Tendsto (fun j => x (φ j)) Filter.atTop (nhds XHat) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hQdiff_sub : Filter.Tendsto (fun j => extraQ U x (φ j) - extraQ U x (φ j + 1))
      Filter.atTop (nhds 0) :=
    (continuous_fst.continuousAt.tendsto.comp hdiff_zero).comp hφ_mono.tendsto_atTop
  have hXdiff_sub : Filter.Tendsto (fun j => x (φ j) - x (φ j + 1))
      Filter.atTop (nhds 0) :=
    (continuous_snd.continuousAt.tendsto.comp hdiff_zero).comp hφ_mono.tendsto_atTop
  have hQsucc_sub : Filter.Tendsto (fun j => extraQ U x (φ j + 1)) Filter.atTop (nhds QHat) := by
    have h := hQ_sub.sub hQdiff_sub
    simpa using h
  have hXsucc_sub : Filter.Tendsto (fun j => x (φ j + 1)) Filter.atTop (nhds XHat) := by
    have h := hX_sub.sub hXdiff_sub
    simpa using h
  -- Show (XHat, QHat) is an optimal pair!
  have hUXHat : U * XHat = 0 := by
    have h1 : Filter.Tendsto (fun j => U * x (φ j + 1)) Filter.atTop (nhds (U * XHat)) :=
      (continuous_const.matrix_mul continuous_id).continuousAt.tendsto.comp hXsucc_sub
    have h2 : Filter.Tendsto (fun j => U * x (φ j + 1)) Filter.atTop (nhds 0) := by
      have heq : (fun j => U * x (φ j + 1)) =
          (fun j => -(extraQ U x (φ j) - extraQ U x (φ j + 1))) := by
        ext j r c; rw [extraQ_succ]; simp
      rw [heq]
      simpa using hQdiff_sub.neg
    exact tendsto_nhds_unique h1 h2
  have hQHat_range : ∃ P : Matrix (Fin n) (Fin p) ℝ, QHat = U * P := by
    -- Every Q k = U * (∑_{t ≤ k} x t) is orthogonal to ker U = span 1
    have hnullU := extraPsdSqrt_null hA1 hU
    have hUT : U.transpose = U := extraIsHermitian_transpose hU.1
    have hU1 : U.mulVec (fun _ => 1) = 0 := (hnullU _).mpr ⟨1, rfl⟩
    have hcol_sum : ∀ j : Fin p, ∑ i : Fin n, QHat i j = 0 := by
      intro j
      have hlim_sum : Filter.Tendsto (fun m => ∑ i : Fin n, extraQ U x (φ m) i j)
          Filter.atTop (nhds (∑ i : Fin n, QHat i j)) := by
        have hcont_sum : Continuous (fun M : Matrix (Fin n) (Fin p) ℝ => ∑ i : Fin n, M i j) :=
          extraContinuous_sum _ _ fun i _ => (continuous_apply j).comp (continuous_apply i)
        exact hcont_sum.continuousAt.tendsto.comp hQ_sub
      have hconst0 : ∀ m, ∑ i : Fin n, extraQ U x (φ m) i j = 0 := by
        intro m
        have hQm : extraQ U x (φ m) = U * ∑ t ∈ Finset.range (φ m + 1), x t := by
          unfold extraQ; rw [Matrix.mul_sum]
        rw [hQm]
        have hdot : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ
            U.mulVec (fun k => (∑ t ∈ Finset.range (φ m + 1), x t) k j) = 0 := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUT, hU1, zero_dotProduct]
        simpa [dotProduct, Matrix.mulVec, Matrix.mul_apply] using hdot
      have hlim0 : Filter.Tendsto (fun m => ∑ i : Fin n, extraQ U x (φ m) i j)
          Filter.atTop (nhds 0) := by
        simp only [hconst0]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hlim_sum hlim0
    have hex : ∀ j : Fin p, ∃ v : Fin n → ℝ, U.mulVec (U.mulVec v) = fun i => QHat i j :=
      fun j => extraExists_preimage_sq hU.1 hnullU _ (hcol_sum j)
    choose Vcol hVcol using hex
    let Vmat : Matrix (Fin n) (Fin p) ℝ := fun i j => Vcol j i
    refine ⟨U * Vmat, ?_⟩
    ext i j
    have h := congrFun (hVcol j) i
    have hmul : (U * (U * Vmat)) i j = U.mulVec (U.mulVec (Vcol j)) i := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rfl
    rw [hmul, h]
  have hUQHat : U * QHat + α • extraGradMat grad XHat = 0 := by
    have hnullU := extraPsdSqrt_null hA1 hU
    have hconsHat : extraIsConsensual XHat := extraConsensual_of_nullSpanOne hnullU hUXHat
    have hnullIW := (extra_prop22 n hn W Wt hA1).1
    have hIW1 : (1 - W).mulVec (fun _ => 1) = 0 := (hnullIW _).mpr ⟨1, rfl⟩
    have hWt1 : (1 - Wt).mulVec (fun _ => 1) = 0 := hA1.2.2.2.1
    have hM1 : (1 + W - (2 : ℝ) • Wt).mulVec (fun _ => 1) = 0 := by
      have hmat : (1 + W - (2 : ℝ) • Wt : Matrix (Fin n) (Fin n) ℝ) =
          (2 : ℝ) • (1 - Wt) - (1 - W) := by
        ext i j; simp; ring
      rw [hmat, Matrix.sub_mulVec, Matrix.smul_mulVec, hWt1, hIW1, smul_zero, sub_zero]
    have hMXHat : (1 + W - (2 : ℝ) • Wt) * XHat = 0 :=
      extraMul_const_eq_zero_of_mulVec_one hM1 hconsHat
    have hLHS_lim : Filter.Tendsto
        (fun j => (1 + W - (2 : ℝ) • Wt) * x (φ j + 1) + Wt * (x (φ j + 1) - x (φ j)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun j => (1 + W - (2 : ℝ) • Wt) * x (φ j + 1))
          Filter.atTop (nhds ((1 + W - (2 : ℝ) • Wt) * XHat)) :=
        (continuous_const.matrix_mul continuous_id).continuousAt.tendsto.comp hXsucc_sub
      have h2 : Filter.Tendsto (fun j => Wt * (x (φ j + 1) - x (φ j)))
          Filter.atTop (nhds (Wt * (0 : Matrix (Fin n) (Fin p) ℝ))) := by
        have hneg : Filter.Tendsto (fun j => x (φ j + 1) - x (φ j))
            Filter.atTop (nhds (0 : Matrix (Fin n) (Fin p) ℝ)) := by
          have h := hXdiff_sub.neg
          simpa using h
        have hmul_cont : Continuous (fun M : Matrix (Fin n) (Fin p) ℝ => Wt * M) :=
          continuous_const.matrix_mul continuous_id
        exact hmul_cont.continuousAt.tendsto.comp hneg
      have hsum := h1.add h2
      simpa [hMXHat] using hsum
    have hRHS_lim : Filter.Tendsto
        (fun j => -(U * extraQ U x (φ j + 1)) - α • extraGradMat grad (x (φ j)))
        Filter.atTop (nhds (-(U * QHat) - α • extraGradMat grad XHat)) := by
      have h1 : Filter.Tendsto (fun j => -(U * extraQ U x (φ j + 1)))
          Filter.atTop (nhds (-(U * QHat))) :=
        ((continuous_const.matrix_mul continuous_id).neg).continuousAt.tendsto.comp hQsucc_sub
      have h2 : Filter.Tendsto (fun j => α • extraGradMat grad (x (φ j)))
          Filter.atTop (nhds (α • extraGradMat grad XHat)) := by
        have hsmul_cont : Continuous (fun M : Matrix (Fin n) (Fin p) ℝ => α • extraGradMat grad M) :=
          continuous_pi fun i => continuous_pi fun j => by
            have hEntry : Continuous (fun M : Matrix (Fin n) (Fin p) ℝ => M i j) :=
              (continuous_apply j).comp (continuous_apply i)
            have hg_ij : Continuous (fun M : Matrix (Fin n) (Fin p) ℝ => extraGradMat grad M i j) :=
              hEntry.comp (extraGradMat_continuous hn hA2)
            have heq_f : (fun M : Matrix (Fin n) (Fin p) ℝ => (α • extraGradMat grad M) i j) =
                (fun M : Matrix (Fin n) (Fin p) ℝ => α * extraGradMat grad M i j) := by
              ext M; simp [Matrix.smul_apply, smul_eq_mul]
            rw [heq_f]
            exact continuous_const.mul hg_ij
        exact hsmul_cont.continuousAt.tendsto.comp hX_sub
      exact h1.sub h2
    have heq_fn : (fun j => (1 + W - (2 : ℝ) • Wt) * x (φ j + 1) + Wt * (x (φ j + 1) - x (φ j))) =
        (fun j => -(U * extraQ U x (φ j + 1)) - α • extraGradMat grad (x (φ j))) := by
      ext j r c
      exact congrFun (congrFun (extraRecursion_raw hU hiter (φ j)) r) c
    rw [heq_fn] at hLHS_lim
    have hneg0 : -(U * QHat) - α • extraGradMat grad XHat = 0 :=
      tendsto_nhds_unique hRHS_lim hLHS_lim
    have hfinal : U * QHat + α • extraGradMat grad XHat =
        -(-(U * QHat) - α • extraGradMat grad XHat) := by abel
    rw [hfinal, hneg0, neg_zero]
  have hoptHat : extraOptPair U grad α XHat QHat := ⟨hQHat_range, hUQHat, hUXHat⟩
  -- Contraction w.r.t. (XHat, QHat) gives full convergence!
  refine ⟨XHat, QHat, hoptHat, ?_⟩
  let dHat : ℕ → ℝ := fun k => extraZNormSq Wt (extraQ U x k - QHat) (x k - XHat)
  have hdHat_anti : Antitone dHat := antitone_nat_of_succ_le fun k => by
    have hc := hcontr XHat QHat hoptHat k
    have hs_nn : 0 ≤ s k := extraZNormSq_nonneg hA1.2.2.2.2.1.posSemidef _ _
    dsimp only [dHat, s, ζ] at *
    linarith [mul_nonneg hζ_pos.le hs_nn]
  have hdHat_sub : Filter.Tendsto (fun j => dHat (φ j)) Filter.atTop (nhds 0) := by
    have hq_sub0 : Filter.Tendsto (fun j => extraQ U x (φ j) - QHat) Filter.atTop (nhds 0) := by
      have h := hQ_sub.sub (tendsto_const_nhds (x := QHat))
      rwa [sub_self] at h
    have hx_sub0 : Filter.Tendsto (fun j => x (φ j) - XHat) Filter.atTop (nhds 0) := by
      have h := hX_sub.sub (tendsto_const_nhds (x := XHat))
      rwa [sub_self] at h
    have hpair : Filter.Tendsto (fun j => (extraQ U x (φ j) - QHat, x (φ j) - XHat))
        Filter.atTop (nhds ((0 : Matrix (Fin n) (Fin p) ℝ), (0 : Matrix (Fin n) (Fin p) ℝ))) :=
      hq_sub0.prodMk_nhds hx_sub0
    have h := (extraContinuous_zNormSq (p := p) Wt).continuousAt.tendsto.comp hpair
    have h0 : extraZNormSq Wt (0 : Matrix (Fin n) (Fin p) ℝ) 0 = 0 := by
      simp [extraZNormSq, extraFrobNormSq, extraQuadForm, extraFrobInner]
    rw [h0] at h
    exact h
  have hdHat_zero : Filter.Tendsto dHat Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hdHat_sub ⊢
    intro ε hε
    obtain ⟨J, hJ⟩ := hdHat_sub ε hε
    refine ⟨φ J, fun k hk => ?_⟩
    have hle : dHat k ≤ dHat (φ J) := hdHat_anti hk
    have hnn : 0 ≤ dHat k := extraZNormSq_nonneg hA1.2.2.2.2.1.posSemidef _ _
    have hlt := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (extraZNormSq_nonneg hA1.2.2.2.2.1.posSemidef _ _)] at hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  exact extraTendsto_of_zNormSq_zero hn hA1.2.2.2.2.1 hdHat_zero

-- ============================================================================

-- Proof of claim_6 (Proposition 3.4)
-- ============================================================================

private lemma extra_prop34 : extraProp34 := by
  intro a ha_nn hsum
  have hsum0 : Summable a := (summable_nat_add_iff 1).mp hsum
  refine ⟨hsum0.tendsto_atTop_zero, ?_, ?_⟩
  · -- Part (ii): (1/k) * ∑_{t=1}^k a t = O(1/k)
    rw [Asymptotics.isBigO_iff]
    refine ⟨∑' t : ℕ, a (t + 1), Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
    have hsum_le : ∑ t ∈ Finset.Icc 1 k, a t ≤ ∑' t : ℕ, a (t + 1) := by
      have heq : ∑ t ∈ Finset.Icc 1 k, a t = ∑ t ∈ Finset.range k, a (t + 1) := by
        refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_Icc] at ht
          rw [Finset.mem_range]
          omega
        · intro t1 ht1 t2 ht2 h
          rw [Finset.mem_Icc] at ht1 ht2
          omega
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro t ht
          rw [Finset.mem_Icc] at ht
          congr 1
          omega
      rw [heq]
      exact hsum.sum_le_tsum (Finset.range k) (fun t _ => ha_nn (t + 1))
    have hnn1 : 0 ≤ (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, a t :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => ha_nn t)
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))]
    calc (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k, a t
        ≤ (1 / (k : ℝ)) * (∑' t : ℕ, a (t + 1)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (∑' t : ℕ, a (t + 1)) * (1 / (k : ℝ)) := mul_comm _ _
  · -- Part (iii): min_{1 ≤ t ≤ k} a t = o(1/k)
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have htail : Filter.Tendsto (fun m : ℕ => ∑' t : ℕ, a (m + t + 1)) Filter.atTop (nhds 0) := by
      have h1 := tendsto_sum_nat_add (fun t => a (t + 1))
      simpa [add_assoc, add_comm, add_left_comm] using h1
    rw [Metric.tendsto_atTop] at htail
    obtain ⟨M, hM⟩ := htail (c / 3) (by positivity)
    refine Filter.eventually_atTop.mpr ⟨max 2 (2 * M + 2), fun k hk => ?_⟩
    have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
    have hkM : 2 * M + 2 ≤ k := le_trans (le_max_right _ _) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    let m : ℕ := k / 2
    have hm_ge : M ≤ m := by omega
    have hm_pos : 0 < m := by omega
    have hne : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hmin_nn : 0 ≤ extraRunningMin a k := by
      simp only [extraRunningMin, hne, ↓reduceDIte]
      exact Finset.le_inf' hne a fun t _ => ha_nn t
    have hmin_le : ((k - m : ℕ) : ℝ) * extraRunningMin a k ≤
        ∑ t ∈ Finset.Icc (m + 1) k, a t := by
      have hcard : (Finset.Icc (m + 1) k).card = k - m := by
        rw [Nat.card_Icc]; omega
      have hsum_ge : ∑ _t ∈ Finset.Icc (m + 1) k, extraRunningMin a k ≤
          ∑ t ∈ Finset.Icc (m + 1) k, a t := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [Finset.mem_Icc] at ht
        simp only [extraRunningMin, hne, ↓reduceDIte]
        exact Finset.inf'_le a (Finset.mem_Icc.mpr ⟨by omega, ht.2⟩)
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_ge
      exact hsum_ge
    have hblock_le : ∑ t ∈ Finset.Icc (m + 1) k, a t ≤ ∑' t : ℕ, a (m + t + 1) := by
      have heq : ∑ t ∈ Finset.Icc (m + 1) k, a t =
          ∑ t ∈ Finset.range (k - m), a (m + t + 1) := by
        refine Finset.sum_bij (fun t _ => t - (m + 1)) ?_ ?_ ?_ ?_
        · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
        · intro t1 ht1 t2 ht2 h; rw [Finset.mem_Icc] at ht1 ht2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨m + j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro t ht; rw [Finset.mem_Icc] at ht; congr 1; omega
      rw [heq]
      have hsum_m : Summable (fun t : ℕ => a (m + t + 1)) := by
        have h := (summable_nat_add_iff m).mpr hsum
        simpa [add_assoc, add_comm, add_left_comm] using h
      exact hsum_m.sum_le_tsum (Finset.range (k - m)) (fun t _ => ha_nn _)
    have htail_lt : ∑' t : ℕ, a (m + t + 1) < c / 3 := by
      have h := hM m hm_ge
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (tsum_nonneg fun t => ha_nn _)] at h
      exact h
    have hkm_ge : (k : ℝ) / 3 ≤ ((k - m : ℕ) : ℝ) := by
      have hnat : k ≤ 3 * (k - m) := by omega
      have hcast : (k : ℝ) ≤ 3 * ((k - m : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hkmin : (k : ℝ) * extraRunningMin a k ≤ c := by
      have h1 : ((k : ℝ) / 3) * extraRunningMin a k ≤
          ((k - m : ℕ) : ℝ) * extraRunningMin a k :=
        mul_le_mul_of_nonneg_right hkm_ge hmin_nn
      linarith
    rw [Real.norm_of_nonneg hmin_nn, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))]
    calc extraRunningMin a k = ((k : ℝ) * extraRunningMin a k) * (1 / (k : ℝ)) := by
          field_simp [hk_pos.ne']
      _ ≤ c * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right hkmin (by positivity)

-- ============================================================================

-- Proof of claim_7 (Theorem 3.5)
-- ============================================================================

theorem prove_claim_2 : claim_2 := by
  intro n p hn hp G W Wt U hA1Full hU f grad L hA2 hA3 α hα hα_ub x hiter
  have hA1 : extraAssump1Core W Wt := hA1Full.2.2
  -- First obtain summability of stepSq from Theorem 3.3
  obtain ⟨hcontr, XStar, QStar, hopt, _⟩ :=
    prove_claim_1 n p hn hp G W Wt U hA1Full hU f grad L hA2 hA3 α hα hα_ub x hiter
  have hlmin_pos : 0 < extraMinEig hn Wt hA1.2.1 := extraMinEig_pos hn hA1.2.2.2.2.1
  set ζ := 1 - α * extraLf hn L / (2 * extraMinEig hn Wt hA1.2.1)
  have hζ_pos : 0 < ζ := by
    dsimp only [ζ]
    have h2 : α * extraLf hn L / (2 * extraMinEig hn Wt hA1.2.1) < 1 :=
      (div_lt_one (by positivity)).mpr hα_ub
    linarith
  let stepSq := fun t =>
    extraZNormSq Wt (extraQ U x t - extraQ U x (t + 1)) (x t - x (t + 1))
  let optRes := fun t =>
    extraQuadForm Wt (U * extraQ U x t + α • extraGradMat grad (x t))
  let conRes := fun t =>
    extraFrobNormSq (U * x t)
  have hstep_nn : ∀ t, 0 ≤ stepSq t := fun t =>
    extraZNormSq_nonneg hA1.2.2.2.2.1.posSemidef _ _
  have hstep_sum_le : ∀ N, ∑ t ∈ Finset.range N, stepSq t ≤
      extraZNormSq Wt (extraQ U x 0 - QStar) (x 0 - XStar) / ζ := by
    intro N
    have h1 : ζ * ∑ t ∈ Finset.range N, stepSq t ≤
        extraZNormSq Wt (extraQ U x 0 - QStar) (x 0 - XStar) -
        extraZNormSq Wt (extraQ U x N - QStar) (x N - XStar) := by
      rw [Finset.mul_sum]
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have hc := hcontr XStar QStar hopt N
        dsimp only [stepSq, ζ] at *
        linarith
    have hnn := extraZNormSq_nonneg hA1.2.2.2.2.1.posSemidef (extraQ U x N - QStar) (x N - XStar)
    exact (le_div_iff₀ hζ_pos).mpr (by linarith)
  have hstep_summable : Summable stepSq := summable_of_sum_range_le hstep_nn hstep_sum_le
  have hstep_summable1 : Summable (fun t => stepSq (t + 1)) :=
    (summable_nat_add_iff 1).mpr hstep_summable
  have h6_step := extra_prop34 stepSq hstep_nn hstep_summable1
  -- Next prove summability of optRes and conRes using (eq:FOOR) and (eq:FOOR_2)
  let Bmat : Matrix (Fin n) (Fin n) ℝ := (1 - Wt) * Wt * (1 - Wt)
  have hWtT : Wt.transpose = Wt := extraIsHermitian_transpose hA1.2.1
  have hB_herm : Bmat.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Bmat, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hWtT,
      Matrix.mul_assoc]
  have hB_null : ∀ v : Fin n → ℝ, (Wt - W).mulVec v = 0 → Bmat.mulVec v = 0 := by
    intro v hv
    have hWWt : (W - Wt).mulVec v = 0 := by
      have : W - Wt = -(Wt - W) := by abel
      rw [this, Matrix.neg_mulVec, hv, neg_zero]
    obtain ⟨c, rfl⟩ := (hA1.2.2.1 v).mp hWWt
    have h1Wt : (1 - Wt).mulVec (fun _ => c) = 0 := by
      have : (fun _ : Fin n => c) = c • (fun _ : Fin n => (1 : ℝ)) := by ext i; simp
      rw [this, Matrix.mulVec_smul, hA1.2.2.2.1, smul_zero]
    dsimp only [Bmat]; rw [← Matrix.mulVec_mulVec, h1Wt, Matrix.mulVec_zero]
  obtain ⟨υ, hυ_nn, hυ_le⟩ := extraQuadForm_le_mul_of_null_subset hA1.2.2.2.2.2.2 hB_herm hB_null
  set ρ : ℝ := υ + 2
  have hρ_gt1 : 1 < ρ := by linarith
  have h1_sub_pos : 0 < 1 - υ / (ρ - 1) := by
    have : υ / (ρ - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  -- Key pointwise bound for every t:
  -- stepSq t ≥ conRes (t + 1) + (1 / ρ) * optRes t - (υ / (ρ - 1)) * conRes t
  have hfoor : ∀ t : ℕ,
      conRes (t + 1) + (1 / ρ) * optRes t - (υ / (ρ - 1)) * conRes t ≤ stepSq t := by
    intro t
    have hq_eq : extraQ U x t - extraQ U x (t + 1) = -(U * x (t + 1)) := by
      rw [extraQ_succ]; abel
    have hq_norm : extraFrobNormSq (extraQ U x t - extraQ U x (t + 1)) = conRes (t + 1) := by
      rw [hq_eq]
      simp only [conRes, extraFrobNormSq, extraFrobInner_neg_left, extraFrobInner_neg_right, neg_neg]
    have hx_eq : x t - x (t + 1) =
        (U * extraQ U x t + α • extraGradMat grad (x t)) + (1 - Wt) * x t := by
      have htel := extraTelescoping hiter t
      rw [← extraU_mul_Q hU x t] at htel
      rw [htel, Matrix.sub_mul, Matrix.one_mul]
      abel
    -- ‖a + b‖_Wt^2 ≥ (1/ρ) ‖a‖_Wt^2 - (1/(ρ-1)) ‖b‖_Wt^2
    have hquad_ineq : ∀ A B : Matrix (Fin n) (Fin p) ℝ,
        (1 / ρ) * extraQuadForm Wt A - (1 / (ρ - 1)) * extraQuadForm Wt B ≤
          extraQuadForm Wt (A + B) := by
      intro A B
      have hρ0 : 0 < ρ := by linarith
      have hρ1 : 0 < ρ - 1 := by linarith
      have hnn : 0 ≤ extraQuadForm Wt (((ρ - 1) • A) + (ρ • B)) :=
        extraPosSemidef_quadForm_nonneg hA1.2.2.2.2.1.posSemidef _
      have hexp : extraQuadForm Wt (((ρ - 1) • A) + (ρ • B)) =
          (ρ - 1) ^ 2 * extraQuadForm Wt A +
          2 * (ρ - 1) * ρ * extraFrobInner A (Wt * B) +
          ρ ^ 2 * extraQuadForm Wt B := by
        simp only [extraQuadForm_eq_frobInner, Matrix.mul_add, Matrix.mul_smul,
          extraFrobInner_add_left, extraFrobInner_add_right, extraFrobInner_smul_left,
          extraFrobInner_smul_right]
        have hsym : extraFrobInner B (Wt * A) = extraFrobInner A (Wt * B) := by
          rw [extraFrobInner_comm, extraFrobInner_mul_herm hA1.2.1]
        rw [hsym]
        ring
      have hpol := extraQuadForm_polar hA1.2.1 A B
      have hcomb : (ρ - 1) * extraQuadForm Wt A - ρ * extraQuadForm Wt B ≤
          (ρ - 1) * ρ * extraQuadForm Wt (A + B) := by
        nlinarith [hnn, hexp, hpol]
      have hprod_pos : 0 < (ρ - 1) * ρ := mul_pos hρ1 hρ0
      have hdiv := (div_le_iff₀ hprod_pos).mpr (by linarith :
        ((ρ - 1) * extraQuadForm Wt A - ρ * extraQuadForm Wt B) ≤
          extraQuadForm Wt (A + B) * ((ρ - 1) * ρ))
      have hident : ((ρ - 1) * extraQuadForm Wt A - ρ * extraQuadForm Wt B) / ((ρ - 1) * ρ) =
          (1 / ρ) * extraQuadForm Wt A - (1 / (ρ - 1)) * extraQuadForm Wt B := by
        field_simp [hρ0.ne', hρ1.ne']
      linarith
    have hB_eq : extraQuadForm Wt ((1 - Wt) * x t) = extraQuadForm Bmat (x t) := by
      unfold extraQuadForm Bmat
      have h1T : (1 - Wt).transpose = 1 - Wt := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, hWtT]
      rw [Matrix.transpose_mul, h1T]; simp only [Matrix.mul_assoc]
    have hB_bound : extraQuadForm Bmat (x t) ≤ υ * conRes t := by
      have h := hυ_le p (x t)
      have hcon : extraQuadForm (Wt - W) (x t) = conRes t := by
        rw [← hU.2.2, extraQuadForm_sq_eq hU.1]
      rw [hcon] at h
      exact h
    have hquad_t := hquad_ineq (U * extraQ U x t + α • extraGradMat grad (x t)) ((1 - Wt) * x t)
    rw [← hx_eq, hB_eq] at hquad_t
    have hdiv_le : (1 / (ρ - 1)) * extraQuadForm Bmat (x t) ≤ (υ / (ρ - 1)) * conRes t := by
      have hmul := mul_le_mul_of_nonneg_left hB_bound (by positivity : 0 ≤ 1 / (ρ - 1))
      linarith [show 1 / (ρ - 1) * (υ * conRes t) = υ / (ρ - 1) * conRes t by ring]
    dsimp only [stepSq, extraZNormSq, optRes]
    rw [hq_norm]
    linarith
  -- Sum hfoor from t = 0 to N - 1 to deduce summability of both optRes and conRes
  have hsum_comb : ∀ N : ℕ,
      (1 - υ / (ρ - 1)) * ∑ t ∈ Finset.range N, conRes t +
      (1 / ρ) * ∑ t ∈ Finset.range N, optRes t ≤
      ∑ t ∈ Finset.range N, stepSq t + conRes 0 := by
    intro N
    have h1 : ∑ t ∈ Finset.range N,
        (conRes (t + 1) + (1 / ρ) * optRes t - (υ / (ρ - 1)) * conRes t) ≤
        ∑ t ∈ Finset.range N, stepSq t :=
      Finset.sum_le_sum fun t _ => hfoor t
    have htel_all : ∀ M : ℕ, ∑ t ∈ Finset.range M, conRes (t + 1) + conRes 0 =
        ∑ t ∈ Finset.range M, conRes t + conRes M := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linarith
    have htel := htel_all N
    have hsplit : ∑ t ∈ Finset.range N,
        (conRes (t + 1) + (1 / ρ) * optRes t - (υ / (ρ - 1)) * conRes t) =
        ∑ t ∈ Finset.range N, conRes (t + 1) +
        (1 / ρ) * ∑ t ∈ Finset.range N, optRes t -
        (υ / (ρ - 1)) * ∑ t ∈ Finset.range N, conRes t := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hconN_nn : 0 ≤ conRes N := extraFrobNormSq_nonneg _
    linarith
  have hopt_nn : ∀ t, 0 ≤ optRes t := fun t =>
    extraPosSemidef_quadForm_nonneg hA1.2.2.2.2.1.posSemidef _
  have hcon_nn : ∀ t, 0 ≤ conRes t := fun t => extraFrobNormSq_nonneg _
  have hopt_summable : Summable optRes := by
    refine summable_of_sum_range_le hopt_nn
      (c := ρ * (extraZNormSq Wt (extraQ U x 0 - QStar) (x 0 - XStar) / ζ + conRes 0)) fun N => ?_
    have h1 := hsum_comb N
    have h2 := hstep_sum_le N
    have hcon_sum_nn : 0 ≤ ∑ t ∈ Finset.range N, conRes t :=
      Finset.sum_nonneg fun t _ => hcon_nn t
    have h3 : (1 / ρ) * ∑ t ∈ Finset.range N, optRes t ≤
        extraZNormSq Wt (extraQ U x 0 - QStar) (x 0 - XStar) / ζ + conRes 0 := by
      nlinarith [mul_nonneg h1_sub_pos.le hcon_sum_nn]
    have hρ_pos : 0 < ρ := by linarith
    have := mul_le_mul_of_nonneg_left h3 hρ_pos.le
    rw [← mul_assoc, mul_one_div_cancel hρ_pos.ne', one_mul] at this
    exact this
  have hcon_summable : Summable conRes := by
    refine summable_of_sum_range_le hcon_nn
      (c := (extraZNormSq Wt (extraQ U x 0 - QStar) (x 0 - XStar) / ζ + conRes 0) /
        (1 - υ / (ρ - 1))) fun N => ?_
    have h1 := hsum_comb N
    have h2 := hstep_sum_le N
    have hopt_sum_nn : 0 ≤ ∑ t ∈ Finset.range N, optRes t :=
      Finset.sum_nonneg fun t _ => hopt_nn t
    have h3 : (1 - υ / (ρ - 1)) * ∑ t ∈ Finset.range N, conRes t ≤
        extraZNormSq Wt (extraQ U x 0 - QStar) (x 0 - XStar) / ζ + conRes 0 := by
      have hρ_pos : 0 < ρ := by linarith
      nlinarith [mul_nonneg (by positivity : 0 ≤ 1 / ρ) hopt_sum_nn]
    exact (le_div_iff₀ h1_sub_pos).mpr (by linarith)
  have h6_opt := extra_prop34 optRes hopt_nn ((summable_nat_add_iff 1).mpr hopt_summable)
  have h6_con := extra_prop34 conRes hcon_nn ((summable_nat_add_iff 1).mpr hcon_summable)
  exact ⟨h6_step.2.1, h6_step.2.2, h6_opt.2.1, h6_con.2.1, h6_opt.2.2, h6_con.2.2⟩

-- ============================================================================

-- Refutation of claim_8 (Proposition 3.6 printed statement bug)
-- ============================================================================

theorem refute_claim_3 : ¬ claim_3 := by
  intro hclaim
  let G : SimpleGraph (Fin 2) := ⊤
  let W : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
  let Wt : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]
  have hA1 : extraAssump1 G W Wt := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun u v => by
        by_cases h : u = v
        · subst h; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable h⟩
    · intro i j hij hnot
      exact absurd hij hnot
    · ext i j; fin_cases i <;> fin_cases j <;> simp [W]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Wt]
    · intro v
      constructor
      · intro hv
        have h0 := congrFun hv 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, W, Wt,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Pi.zero_apply] at h0
        refine ⟨v 0, ?_⟩
        ext i; fin_cases i
        · rfl
        · change v 1 = v 0; linarith
      · rintro ⟨c, rfl⟩
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, W, Wt] <;> ring
    · ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Wt] <;> norm_num
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Wt], fun v hv => ?_⟩
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Wt,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hv
        ext i; fin_cases i <;> [exact h.1; exact h.2]
      rcases hne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
    · have hzero : ((1 / 2 : ℝ) • (1 + W)) - Wt = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [W, Wt] <;> norm_num
      rw [hzero]
      exact Matrix.PosSemidef.zero
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [W, Wt], fun v => ?_⟩
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
        W, Wt, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      nlinarith [sq_nonneg (v 0 - v 1)]
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun i x => if i = 0 then (x 0) ^ 2 else 0
  let grad : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun i x => if i = 0 then WithLp.toLp 2 (fun _ => 2 * x 0) else 0
  let L : Fin 2 → ℝ := ![2, 0]
  have hA2 : extraAssump2 f grad L := by
    intro i
    fin_cases i
    · change 0 ≤ L 0 ∧ ConvexOn ℝ Set.univ (f 0) ∧
        (∀ x, HasGradientAt (f 0) (grad 0 x) x) ∧
        (∀ x y, ‖grad 0 x - grad 0 y‖ ≤ L 0 * ‖x - y‖)
      refine ⟨by simp [L], ?_, ?_, ?_⟩
      · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
        simp only [f, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hsq : 0 ≤ a * b * (x 0 - y 0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
        nlinarith [show a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 =
          a * b * (x 0 - y 0) ^ 2 by nlinarith]
      · intro x
        rw [hasGradientAt_iff_hasFDerivAt]
        have hf0 : f 0 = fun y : EuclideanSpace ℝ (Fin 1) => (y 0) ^ 2 := by
          ext y; simp [f]
        rw [hf0]
        have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => y 0)
            ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
              (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearMap) x :=
          ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
            (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearMap).hasFDerivAt
        have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => (y 0) ^ 2)
            ((((2 : ℕ) : ℝ) * (x 0) ^ (2 - 1)) •
              ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
                (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearMap)) x := by
          simpa using hproj.pow 2
        have heq_fderiv : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (grad 0 x) =
            (((2 : ℕ) : ℝ) * (x 0) ^ (2 - 1)) •
              ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
                (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearMap) := by
          ext y
          simp [grad, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
            dotProduct]
          ring
        rw [heq_fderiv]
        exact hsq
      · intro x y
        simp only [grad, ↓reduceIte, L, Matrix.cons_val_zero]
        have h1 : ‖WithLp.toLp 2 (fun _ : Fin 1 => 2 * x 0) -
            WithLp.toLp 2 (fun _ : Fin 1 => 2 * y 0)‖ = |2 * (x 0 - y 0)| := by
          rw [EuclideanSpace.norm_eq]
          simp [Real.norm_eq_abs, ← mul_sub, Real.sqrt_sq_eq_abs]
        have h2 : ‖x - y‖ = |x 0 - y 0| := by
          rw [EuclideanSpace.norm_eq]
          simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
        rw [h1, h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · refine ⟨by simp [L], ?_, ?_, ?_⟩
      · refine ⟨convex_univ, fun x _ y _ a b _ _ _ => ?_⟩
        simp [f]
      · intro x
        rw [hasGradientAt_iff_hasFDerivAt]
        have h0 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 1) => (0 : ℝ)) 0 x :=
          hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x
        simpa [f, grad] using h0
      · intro x y
        simp [grad, L]
  have hopt0 : extraIsOptimal f (0 : EuclideanSpace ℝ (Fin 1)) := by
    intro x
    unfold extraFBar
    simp only [Fin.sum_univ_two, f, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.one_ne_ofNat,
      PiLp.zero_apply, add_zero]
    norm_num
    exact sq_nonneg (x 0)
  have hrsc_bar : extraRSCBar grad (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    refine ⟨zero_lt_one, fun x => ?_⟩
    simp only [sub_zero, one_mul, Fin.sum_univ_two, grad, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.one_ne_ofNat, add_zero, Nat.cast_ofNat]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    ring_nf
    exact le_rfl
  have h8 := (hclaim 2 1 (by norm_num) (by norm_num) G W Wt hA1 f grad L hA2 1 zero_lt_one 0 hopt0).2 1 hrsc_bar
  obtain ⟨μg, hμg_ge, _, hμg_ineq⟩ := h8
  let X : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
  have hineq := hμg_ineq X
  have hXStar : extraConstMat (n := 2) (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
    ext i j; simp [extraConstMat]
  rw [hXStar, sub_zero] at hineq
  have hnorm_X : extraFrobNormSq X = 1 := by
    rw [extraFrobNormSq_eq_sum_sq]
    simp [Fin.sum_univ_two, Fin.sum_univ_one, X]
  have hgrad_X : extraGradMat grad X = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [extraGradMat, grad, extraRow, X]
  have hgrad_0 : extraGradMat grad (0 : Matrix (Fin 2) (Fin 1) ℝ) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [extraGradMat, grad, extraRow]
  have hrhs : extraFrobInner
      (extraGradMat grad X - extraGradMat grad 0 + (1 / (2 * (1 : ℝ))) • ((Wt - W) * X)) X = 1 / 8 := by
    rw [hgrad_X, hgrad_0, sub_self, zero_add, extraFrobInner_eq_sum]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.sub_apply, W, Wt, X,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    norm_num
  rw [hnorm_X, mul_one, hrhs] at hineq
  linarith

-- ============================================================================

-- Proof of claim_9 (Theorem 3.7)
-- ============================================================================

theorem prove_claim_4 : claim_4 := by
  intro n p hn _hp G W Wt U hA1Full hU f grad L hA2 _ α μg hα hμg hα_ub x hiter XStar QStar hopt hrsc
  have hA1 : extraAssump1Core W Wt := hA1Full.2.2
  have hlmin_pos : 0 < extraMinEig hn Wt hA1.2.1 := extraMinEig_pos hn hA1.2.2.2.2.1
  -- Choose η strictly between α * Lf^2 / λ_min(Wt) and 2 * μg
  have hgap : α * (extraLf hn L) ^ 2 / extraMinEig hn Wt hA1.2.1 < 2 * μg :=
    (div_lt_iff₀ hlmin_pos).mpr hα_ub
  set η : ℝ := (α * (extraLf hn L) ^ 2 / extraMinEig hn Wt hA1.2.1 + 2 * μg) / 2
  have hη_pos : 0 < η := by
    have : 0 ≤ α * (extraLf hn L) ^ 2 / extraMinEig hn Wt hA1.2.1 := by positivity
    dsimp only [η]; linarith
  have hη_lt : η < 2 * μg := by dsimp only [η]; linarith
  have hη_gt : α * (extraLf hn L) ^ 2 / extraMinEig hn Wt hA1.2.1 < η := by
    dsimp only [η]; linarith
  -- Coercivity of U on range(U) and operator norm bounds for I + W - 2*Wt and Wt
  obtain ⟨cU, hcU_pos, hcU⟩ := extraPsd_range_coercive hU.1
  obtain ⟨C1, hC1_nn, hC1⟩ := extraExists_opNormSq_bound (1 + W - (2 : ℝ) • Wt)
  obtain ⟨C2, hC2_nn, hC2⟩ := extraExists_opNormSq_bound Wt
  obtain ⟨CWt, hCWt_pos, hCWt⟩ := extraExists_upper_quadForm hA1.2.1
  -- Constants A, B such that ‖q^{k+1} - q*‖_F^2 ≤ A ‖x^{k+1} - x*‖_F^2 + B ‖x^k - x^{k+1}‖_F^2
  let Aconst : ℝ := (4 * C1 + 4 * α ^ 2 * (extraLf hn L) ^ 2) / cU
  let Bconst : ℝ := (4 * C2 + 4 * α ^ 2 * (extraLf hn L) ^ 2) / cU
  have hA_nn : 0 ≤ Aconst := by positivity
  have hB_nn : 0 ≤ Bconst := by positivity
  -- Positive slacks for x^{k+1} - x* and x^k - x^{k+1}
  have hslack1 : 0 < α * (2 * μg - η) := mul_pos hα (by linarith)
  have hslack2 : 0 < extraMinEig hn Wt hA1.2.1 - α * (extraLf hn L) ^ 2 / η := by
    have h1 : α * (extraLf hn L) ^ 2 < η * extraMinEig hn Wt hA1.2.1 :=
      (div_lt_iff₀ hlmin_pos).mp hη_gt
    have h2 : α * (extraLf hn L) ^ 2 / η < extraMinEig hn Wt hA1.2.1 :=
      (div_lt_iff₀ hη_pos).mpr (by linarith)
    linarith
  -- Choose explicit δ > 0
  let δ : ℝ := min (α * (2 * μg - η) / (CWt + Aconst))
    ((extraMinEig hn Wt hA1.2.1 - α * (extraLf hn L) ^ 2 / η) / (Bconst + 1))
  have hδ_pos : 0 < δ := by
    refine lt_min (div_pos hslack1 (by linarith)) (div_pos hslack2 (by linarith))
  have hδ1 : δ * (CWt + Aconst) ≤ α * (2 * μg - η) := by
    have h := min_le_left (α * (2 * μg - η) / (CWt + Aconst))
      ((extraMinEig hn Wt hA1.2.1 - α * (extraLf hn L) ^ 2 / η) / (Bconst + 1))
    exact (le_div_iff₀ (by linarith)).mp h
  have hδ2 : δ * Bconst ≤ extraMinEig hn Wt hA1.2.1 - α * (extraLf hn L) ^ 2 / η := by
    have h := min_le_right (α * (2 * μg - η) / (CWt + Aconst))
      ((extraMinEig hn Wt hA1.2.1 - α * (extraLf hn L) ^ 2 / η) / (Bconst + 1))
    have hmul := (le_div_iff₀ (by linarith : 0 < Bconst + 1)).mp h
    nlinarith
  -- Prove the Q-linear contraction step for every k
  have hqstep : ∀ k : ℕ,
      extraZNormSq Wt (extraQ U x k - QStar) (x k - XStar) ≥
        (1 + δ) * extraZNormSq Wt (extraQ U x (k + 1) - QStar) (x (k + 1) - XStar) := by
    intro k
    have hrec := extra_lemma32 n p hn W Wt U hA1 hU grad α hα x hiter XStar QStar hopt k
    -- Step A: Apply restricted strong convexity of g at x (k + 1)
    have hrsc_k := hrsc.2 (x (k + 1))
    have h1 : 2 * α * μg * extraFrobNormSq (x (k + 1) - XStar) ≤
        extraQuadForm (Wt - W) (x (k + 1) - XStar) +
        2 * α * extraFrobInner (x (k + 1) - XStar)
          (extraGradMat grad (x (k + 1)) - extraGradMat grad (x k)) +
        2 * extraFrobInner (x (k + 1) - XStar)
          (α • (extraGradMat grad (x k) - extraGradMat grad XStar)) := by
      have hmul := mul_le_mul_of_nonneg_left hrsc_k (by positivity : 0 ≤ 2 * α)
      have hrhs_eq :
          2 * α * extraFrobInner
            (extraGradMat grad (x (k + 1)) - extraGradMat grad XStar +
              (1 / (2 * α)) • ((Wt - W) * (x (k + 1) - XStar)))
            (x (k + 1) - XStar) =
          extraQuadForm (Wt - W) (x (k + 1) - XStar) +
          2 * α * extraFrobInner (x (k + 1) - XStar)
            (extraGradMat grad (x (k + 1)) - extraGradMat grad (x k)) +
          2 * extraFrobInner (x (k + 1) - XStar)
            (α • (extraGradMat grad (x k) - extraGradMat grad XStar)) := by
        rw [extraFrobInner_add_left, extraFrobInner_smul_left, extraFrobInner_comm _ (x (k + 1) - XStar),
          extraFrobInner_comm ((Wt - W) * _) (x (k + 1) - XStar), ← extraQuadForm_eq_frobInner]
        have hsplit : extraGradMat grad (x (k + 1)) - extraGradMat grad XStar =
            (extraGradMat grad (x (k + 1)) - extraGradMat grad (x k)) +
            (extraGradMat grad (x k) - extraGradMat grad XStar) := by abel
        rw [hsplit, extraFrobInner_add_right, extraFrobInner_smul_right]
        field_simp [hα.ne']
        ring
      linarith
    -- Substitute Lemma 3.2 into the last term
    have hgrad_eq : α • (extraGradMat grad (x k) - extraGradMat grad XStar) =
        U * (QStar - extraQ U x (k + 1)) + Wt * (x k - x (k + 1)) -
          (1 + W - (2 : ℝ) • Wt) * (x (k + 1) - XStar) := by
      have h1' : -(U * (extraQ U x (k + 1) - QStar)) = U * (QStar - extraQ U x (k + 1)) := by
        rw [Matrix.mul_sub, Matrix.mul_sub]; abel
      have h2' : -(Wt * (x (k + 1) - x k)) = Wt * (x k - x (k + 1)) := by
        rw [Matrix.mul_sub, Matrix.mul_sub]; abel
      have h3' : α • (extraGradMat grad (x k) - extraGradMat grad XStar) =
          -(U * (extraQ U x (k + 1) - QStar)) -
            ((1 + W - (2 : ℝ) • Wt) * (x (k + 1) - XStar) + Wt * (x (k + 1) - x k)) := by
        rw [hrec]; abel
      rw [h3', h1', ← h2']; abel
    have hterm_U : extraFrobInner (x (k + 1) - XStar) (U * (QStar - extraQ U x (k + 1))) =
        extraFrobInner (extraQ U x (k + 1) - extraQ U x k) (QStar - extraQ U x (k + 1)) := by
      rw [← extraFrobInner_mul_herm hU.1, Matrix.mul_sub, hopt.2.2, sub_zero]
      have hqdiff : extraQ U x (k + 1) - extraQ U x k = U * x (k + 1) := by
        rw [extraQ_succ]; abel
      rw [hqdiff]
    have hterm_Wt : extraFrobInner (x (k + 1) - XStar) (Wt * (x k - x (k + 1))) =
        extraFrobInner (x (k + 1) - x k) (Wt * (XStar - x (k + 1))) := by
      rw [extraFrobInner_comm, ← extraFrobInner_mul_herm hA1.2.1]
      have h1' : x k - x (k + 1) = -(x (k + 1) - x k) := by abel
      have h2' : x (k + 1) - XStar = -(XStar - x (k + 1)) := by abel
      rw [h1', h2', Matrix.mul_neg, extraFrobInner_neg_left, extraFrobInner_neg_right, neg_neg,
        extraFrobInner_mul_herm hA1.2.1]
    have hterm_psd : 0 ≤ extraQuadForm (1 + W - (2 : ℝ) • Wt) (x (k + 1) - XStar) := by
      have hpsd : (1 + W - (2 : ℝ) • Wt).PosSemidef := by
        have heq : (1 + W - (2 : ℝ) • Wt : Matrix (Fin n) (Fin n) ℝ) =
            (2 : ℝ) • (((1 / 2 : ℝ) • (1 + W)) - Wt) := by
          ext i j; simp; ring
        rw [heq]
        exact hA1.2.2.2.2.2.1.smul (by norm_num)
      exact extraPosSemidef_quadForm_nonneg hpsd _
    -- Young + Lipschitz for 2 α ⟨x^{k+1} - x*, ∇f(x^{k+1}) - ∇f(x^k)⟩
    have hyoung : 2 * α * extraFrobInner (x (k + 1) - XStar)
        (extraGradMat grad (x (k + 1)) - extraGradMat grad (x k)) ≤
        α * η * extraFrobNormSq (x (k + 1) - XStar) +
        (α * (extraLf hn L) ^ 2 / η) * extraFrobNormSq (x k - x (k + 1)) := by
      have hy := extraFrobInner_le_young (x (k + 1) - XStar)
        (extraGradMat grad (x (k + 1)) - extraGradMat grad (x k)) hη_pos
      have hlip := extraGradMat_lipschitz hn hA2 (x (k + 1)) (x k)
      have hsym_norm : extraFrobNormSq (x (k + 1) - x k) = extraFrobNormSq (x k - x (k + 1)) := by
        have : x (k + 1) - x k = -(x k - x (k + 1)) := by abel
        rw [this]; unfold extraFrobNormSq; rw [extraFrobInner_neg_left, extraFrobInner_neg_right, neg_neg]
      rw [hsym_norm] at hlip
      have h1' := mul_le_mul_of_nonneg_left hy hα.le
      have h2' := mul_le_mul_of_nonneg_left hlip (by positivity : 0 ≤ α * (1 / η))
      linarith [show α * (1 / η * ((extraLf hn L) ^ 2 * extraFrobNormSq (x k - x (k + 1)))) =
        α * (extraLf hn L) ^ 2 / η * extraFrobNormSq (x k - x (k + 1)) by ring]
    -- Three-point identities
    have h3q : 2 * extraFrobInner (extraQ U x (k + 1) - extraQ U x k) (QStar - extraQ U x (k + 1)) =
        extraFrobNormSq (extraQ U x k - QStar) - extraFrobNormSq (extraQ U x (k + 1) - QStar) -
        extraFrobNormSq (extraQ U x k - extraQ U x (k + 1)) := by
      have h := extraQuadForm_three_point (Matrix.isHermitian_one (n := Fin n) (α := ℝ))
        (extraQ U x k) (extraQ U x (k + 1)) QStar
      simpa [extraQuadForm_one, Matrix.one_mul] using h
    have h3x : 2 * extraFrobInner (x (k + 1) - x k) (Wt * (XStar - x (k + 1))) =
        extraQuadForm Wt (x k - XStar) - extraQuadForm Wt (x (k + 1) - XStar) -
        extraQuadForm Wt (x k - x (k + 1)) :=
      extraQuadForm_three_point hA1.2.1 (x k) (x (k + 1)) XStar
    -- Notice ‖x^{k+1} - x*‖_{Wt - W}^2 = ‖q^k - q^{k+1}‖_F^2, so they cancel!
    have hcancel : extraQuadForm (Wt - W) (x (k + 1) - XStar) =
        extraFrobNormSq (extraQ U x k - extraQ U x (k + 1)) := by
      rw [← hU.2.2, extraQuadForm_sq_eq hU.1, Matrix.mul_sub, hopt.2.2, sub_zero]
      have hq : extraQ U x k - extraQ U x (k + 1) = -(U * x (k + 1)) := by
        rw [extraQ_succ]; abel
      rw [hq]; simp [extraFrobNormSq, extraFrobInner_neg_left, extraFrobInner_neg_right]
    -- Therefore zNormSq difference ≥ α(2μg - η)‖x^{k+1} - x*‖_F^2 + ‖x^k - x^{k+1}‖_Wt^2 - (α Lf^2 / η)‖x^k - x^{k+1}‖_F^2
    have hdiff_ge :
        α * (2 * μg - η) * extraFrobNormSq (x (k + 1) - XStar) +
        (extraMinEig hn Wt hA1.2.1 - α * (extraLf hn L) ^ 2 / η) *
          extraFrobNormSq (x k - x (k + 1)) ≤
        extraZNormSq Wt (extraQ U x k - QStar) (x k - XStar) -
        extraZNormSq Wt (extraQ U x (k + 1) - QStar) (x (k + 1) - XStar) := by
      have hexp : extraFrobInner (x (k + 1) - XStar)
          (α • (extraGradMat grad (x k) - extraGradMat grad XStar)) =
          extraFrobInner (extraQ U x (k + 1) - extraQ U x k) (QStar - extraQ U x (k + 1)) +
          extraFrobInner (x (k + 1) - x k) (Wt * (XStar - x (k + 1))) -
          extraQuadForm (1 + W - (2 : ℝ) • Wt) (x (k + 1) - XStar) := by
        rw [hgrad_eq, extraFrobInner_sub_right, extraFrobInner_add_right, hterm_U, hterm_Wt,
          extraQuadForm_eq_frobInner]
      have hmin := extraMinEig_le_quadForm hn hA1.2.1 (x k - x (k + 1))
      unfold extraZNormSq
      linarith [h1, hexp, hyoung, h3q, h3x, hcancel, hterm_psd, hmin]
    -- Step B: Upper bound ‖q^{k+1} - q*‖_F^2 via Lemma 3.2 and coercivity of U on range(U)
    have hq_bound : extraFrobNormSq (extraQ U x (k + 1) - QStar) ≤
        Aconst * extraFrobNormSq (x (k + 1) - XStar) +
        Bconst * extraFrobNormSq (x k - x (k + 1)) := by
      -- q^{k+1} - q* = U * Pdiff
      obtain ⟨PStar, hQStar_eq⟩ := hopt.1
      let Pdiff : Matrix (Fin n) (Fin p) ℝ :=
        (∑ t ∈ Finset.range (k + 2), x t) - PStar
      have hq_in_range : extraQ U x (k + 1) - QStar = U * Pdiff := by
        unfold extraQ Pdiff
        rw [hQStar_eq, Matrix.mul_sub, Matrix.mul_sum]
      have hcoer := hcU p Pdiff
      rw [← hq_in_range] at hcoer
      -- Rewrite U * (q^{k+1} - q*) as sum of 4 matrices
      have hUq_eq : U * (extraQ U x (k + 1) - QStar) =
          -((1 + W - (2 : ℝ) • Wt) * (x (k + 1) - XStar) +
            Wt * (x (k + 1) - x k) +
            α • (extraGradMat grad (x k) - extraGradMat grad (x (k + 1))) +
            α • (extraGradMat grad (x (k + 1)) - extraGradMat grad XStar)) := by
        have hsum_g : α • (extraGradMat grad (x k) - extraGradMat grad XStar) =
            α • (extraGradMat grad (x k) - extraGradMat grad (x (k + 1))) +
            α • (extraGradMat grad (x (k + 1)) - extraGradMat grad XStar) := by
          rw [← smul_add]; congr 1; abel
        rw [hsum_g] at hrec
        have hmove : U * (extraQ U x (k + 1) - QStar) =
            -((-(U * (extraQ U x (k + 1) - QStar)) -
              (α • (extraGradMat grad (x k) - extraGradMat grad (x (k + 1))) +
               α • (extraGradMat grad (x (k + 1)) - extraGradMat grad XStar))) +
              (α • (extraGradMat grad (x k) - extraGradMat grad (x (k + 1))) +
               α • (extraGradMat grad (x (k + 1)) - extraGradMat grad XStar))) := by abel
        rw [hmove, ← hrec]
        abel
      have h4 := extraFrobNormSq_add4_le
        ((1 + W - (2 : ℝ) • Wt) * (x (k + 1) - XStar))
        (Wt * (x (k + 1) - x k))
        (α • (extraGradMat grad (x k) - extraGradMat grad (x (k + 1))))
        (α • (extraGradMat grad (x (k + 1)) - extraGradMat grad XStar))
      have hneg_norm : extraFrobNormSq (U * (extraQ U x (k + 1) - QStar)) =
          extraFrobNormSq
            ((1 + W - (2 : ℝ) • Wt) * (x (k + 1) - XStar) +
              Wt * (x (k + 1) - x k) +
              α • (extraGradMat grad (x k) - extraGradMat grad (x (k + 1))) +
              α • (extraGradMat grad (x (k + 1)) - extraGradMat grad XStar)) := by
        rw [hUq_eq]; unfold extraFrobNormSq; rw [extraFrobInner_neg_left, extraFrobInner_neg_right, neg_neg]
      have hb1 := hC1 p (x (k + 1) - XStar)
      have hb2 : extraFrobNormSq (Wt * (x (k + 1) - x k)) ≤
          C2 * extraFrobNormSq (x k - x (k + 1)) := by
        have h := hC2 p (x (k + 1) - x k)
        have hsym : extraFrobNormSq (x (k + 1) - x k) = extraFrobNormSq (x k - x (k + 1)) := by
          have : x (k + 1) - x k = -(x k - x (k + 1)) := by abel
          rw [this]; unfold extraFrobNormSq; rw [extraFrobInner_neg_left, extraFrobInner_neg_right, neg_neg]
        rw [hsym] at h; exact h
      have hb3 : extraFrobNormSq (α • (extraGradMat grad (x k) - extraGradMat grad (x (k + 1)))) ≤
          α ^ 2 * (extraLf hn L) ^ 2 * extraFrobNormSq (x k - x (k + 1)) := by
        have hsm : extraFrobNormSq (α • (extraGradMat grad (x k) - extraGradMat grad (x (k + 1)))) =
            α ^ 2 * extraFrobNormSq (extraGradMat grad (x k) - extraGradMat grad (x (k + 1))) := by
          unfold extraFrobNormSq
          rw [extraFrobInner_smul_left, extraFrobInner_smul_right]
          ring
        rw [hsm, mul_assoc]
        exact mul_le_mul_of_nonneg_left (extraGradMat_lipschitz hn hA2 (x k) (x (k + 1))) (sq_nonneg α)
      have hb4 : extraFrobNormSq (α • (extraGradMat grad (x (k + 1)) - extraGradMat grad XStar)) ≤
          α ^ 2 * (extraLf hn L) ^ 2 * extraFrobNormSq (x (k + 1) - XStar) := by
        have hsm : extraFrobNormSq (α • (extraGradMat grad (x (k + 1)) - extraGradMat grad XStar)) =
            α ^ 2 * extraFrobNormSq (extraGradMat grad (x (k + 1)) - extraGradMat grad XStar) := by
          unfold extraFrobNormSq
          rw [extraFrobInner_smul_left, extraFrobInner_smul_right]
          ring
        rw [hsm, mul_assoc]
        exact mul_le_mul_of_nonneg_left (extraGradMat_lipschitz hn hA2 (x (k + 1)) XStar) (sq_nonneg α)
      have htot : cU * extraFrobNormSq (extraQ U x (k + 1) - QStar) ≤
          (4 * C1 + 4 * α ^ 2 * (extraLf hn L) ^ 2) * extraFrobNormSq (x (k + 1) - XStar) +
          (4 * C2 + 4 * α ^ 2 * (extraLf hn L) ^ 2) * extraFrobNormSq (x k - x (k + 1)) := by
        linarith [hcoer, hneg_norm, h4, hb1, hb2, hb3, hb4]
      dsimp only [Aconst, Bconst]
      have hdiv : extraFrobNormSq (extraQ U x (k + 1) - QStar) ≤
          ((4 * C1 + 4 * α ^ 2 * (extraLf hn L) ^ 2) * extraFrobNormSq (x (k + 1) - XStar) +
           (4 * C2 + 4 * α ^ 2 * (extraLf hn L) ^ 2) * extraFrobNormSq (x k - x (k + 1))) / cU :=
        (le_div_iff₀ hcU_pos).mpr (by rw [mul_comm]; exact htot)
      have heq_rhs : ((4 * C1 + 4 * α ^ 2 * (extraLf hn L) ^ 2) * extraFrobNormSq (x (k + 1) - XStar) +
          (4 * C2 + 4 * α ^ 2 * (extraLf hn L) ^ 2) * extraFrobNormSq (x k - x (k + 1))) / cU =
          (4 * C1 + 4 * α ^ 2 * (extraLf hn L) ^ 2) / cU * extraFrobNormSq (x (k + 1) - XStar) +
          (4 * C2 + 4 * α ^ 2 * (extraLf hn L) ^ 2) / cU * extraFrobNormSq (x k - x (k + 1)) := by
        ring
      linarith
    -- Step C: Combine Step A and Step B
    have hWt_ub := hCWt p (x (k + 1) - XStar)
    have hδz : δ * extraZNormSq Wt (extraQ U x (k + 1) - QStar) (x (k + 1) - XStar) ≤
        α * (2 * μg - η) * extraFrobNormSq (x (k + 1) - XStar) +
        (extraMinEig hn Wt hA1.2.1 - α * (extraLf hn L) ^ 2 / η) *
          extraFrobNormSq (x k - x (k + 1)) := by
      unfold extraZNormSq
      have h1' : δ * (extraFrobNormSq (extraQ U x (k + 1) - QStar) +
          extraQuadForm Wt (x (k + 1) - XStar)) ≤
          δ * (CWt + Aconst) * extraFrobNormSq (x (k + 1) - XStar) +
          δ * Bconst * extraFrobNormSq (x k - x (k + 1)) := by
        nlinarith [hδ_pos, hq_bound, hWt_ub]
      have h2' := mul_le_mul_of_nonneg_right hδ1 (extraFrobNormSq_nonneg (x (k + 1) - XStar))
      have h3' := mul_le_mul_of_nonneg_right hδ2 (extraFrobNormSq_nonneg (x k - x (k + 1)))
      linarith
    linarith
  -- Deduce O((1 + δ)^{-k}) rates by induction
  have hgeom : ∀ k : ℕ,
      extraZNormSq Wt (extraQ U x k - QStar) (x k - XStar) ≤
        extraZNormSq Wt (extraQ U x 0 - QStar) (x 0 - XStar) * ((1 + δ) ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hqstep k
      have hpos : 0 < 1 + δ := by linarith
      have h1 : extraZNormSq Wt (extraQ U x (k + 1) - QStar) (x (k + 1) - XStar) ≤
          extraZNormSq Wt (extraQ U x k - QStar) (x k - XStar) * (1 + δ)⁻¹ := by
        have := mul_le_mul_of_nonneg_right hk (inv_nonneg.mpr hpos.le)
        rw [mul_comm (1 + δ), mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one] at this
        exact this
      have h2 := mul_le_mul_of_nonneg_right ih (inv_nonneg.mpr hpos.le)
      rw [pow_succ, mul_inv]
      linarith [mul_assoc (extraZNormSq Wt (extraQ U x 0 - QStar) (x 0 - XStar))
        ((1 + δ) ^ k)⁻¹ (1 + δ)⁻¹]
  refine ⟨δ, hδ_pos, hqstep, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨extraZNormSq Wt (extraQ U x 0 - QStar) (x 0 - XStar),
      Filter.Eventually.of_forall fun k => ?_⟩
    rw [Real.norm_of_nonneg (extraZNormSq_nonneg hA1.2.2.2.2.1.posSemidef _ _),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((1 + δ) ^ k)⁻¹)]
    exact hgeom k
  · rw [Asymptotics.isBigO_iff]
    refine ⟨extraZNormSq Wt (extraQ U x 0 - QStar) (x 0 - XStar),
      Filter.Eventually.of_forall fun k => ?_⟩
    rw [Real.norm_of_nonneg (extraPosSemidef_quadForm_nonneg hA1.2.2.2.2.1.posSemidef _),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((1 + δ) ^ k)⁻¹)]
    have hle : extraQuadForm Wt (x k - XStar) ≤
        extraZNormSq Wt (extraQ U x k - QStar) (x k - XStar) := by
      unfold extraZNormSq
      linarith [extraFrobNormSq_nonneg (extraQ U x k - QStar)]
    exact le_trans hle (hgeom k)

end Audit.A7481
