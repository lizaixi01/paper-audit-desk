import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9181

-- AUTO-BUNDLED BY scripts/lean_bundle.py (chunks=20, max_chunk=726, total_lines=10707)

-- === MODULE: M00_Defs.lean ===
-- Full-paper formalisation and verification of arXiv:0912.0071
-- (Chaudhuri, Monteleoni, Sarwate: Differentially Private Empirical Risk Minimization).
-- Covers 18 of 21 numbered Theorem/Lemma/Corollary results:
--   aux_claim_1  : Lemma 1 (lem:sensitivity) - proved
--   aux_claim_2  : Corollary 1 (cor:sensitivity) - proved
--   aux_claim_3  : Theorem 1 (thm:sensitivitypriv) - proved
--   aux_claim_4  : Theorem 2 (thm:objectivepriv) [main] - proved
--   aux_claim_5  : Lemma 2 (lem:detlambda) - proved
--   aux_claim_6  : Corollary 2 (cor:lr) - proved
--   aux_claim_7  : Corollary 3 (cor:svm) - proved
--   aux_claim_8  : Corollary 4 (cor:huber) - proved
--   aux_claim_9  : Lemma 4 (lem:gammaproperty) - proved
--   aux_claim_10 : Lemma 3 (lem:trainerrorsens) - proved
--   aux_claim_11 : Theorem 3 (thm:sensaccuracy) - proved
--   aux_claim_12 : Lemma 5 (lem:trainerrorobj) - refuted (printed erratum)
--   aux_claim_13 : Theorem 4 (thm:objaccuracy) - proved
--   aux_claim_14 : Corollary 5 (cor:accuracylr) - proved
--   aux_claim_15 : Corollary 6 (cor:accuracysvm) - proved
--   aux_claim_16 : Theorem 5 (thm:ker:priv) - refuted (printed erratum)
--   aux_claim_17 : Theorem 8 (thm:tune:priv) - proved
--   aux_claim_18 : Theorem 9 (thm:tune:err) - proved
-- Skipped (see meta.json): Lemma 6, Theorem 6, Theorem 7.

-- ============================================================================
-- Section A: Core definitions (Sections 2-6 of arXiv:0912.0071)
-- ============================================================================

-- Definition 1: lam-strong convexity on Euclidean space R^d
def stronglyConvex {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) : Prop :=
  ∀ (a : ℝ), 0 < a → a < 1 →
  ∀ (f g : EuclideanSpace ℝ (Fin d)),
    H (a • f + (1 - a) • g) ≤
      a * H f + (1 - a) * H g - (1 / 2 : ℝ) * lam * a * (1 - a) * ‖f - g‖ ^ 2

-- Regularized ERM objective for linear binary classification (eq:StdRegERM)
noncomputable def ermObj {n d : ℕ} (lam : ℝ)
    (N : EuclideanSpace ℝ (Fin d) → ℝ) (loss : ℝ → ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (f : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, loss ((D i).2 * inner ℝ f (D i).1) + lam * N f

-- Valid dataset: unit-ball features and bounded labels (|y_i| <= 1, generalizing {-1, 1})
def validDataset {n d : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : Prop :=
  ∀ i : Fin n, ‖(D i).1‖ ≤ 1 ∧ |(D i).2| ≤ 1

-- Adjacent datasets differing in at most one entry
def datasetAdjacent {n d : ℕ}
    (D D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : Prop :=
  ∃ k : Fin n, ∀ i : Fin n, i ≠ k → D' i = D i

-- Algorithm 1 noise normalizer and density (eq:density)
noncomputable def outputPerturbAlpha (d : ℕ) (beta : ℝ) : ℝ :=
  ∫ b : EuclideanSpace ℝ (Fin d), Real.exp (-beta * ‖b‖)

noncomputable def outputPerturbDensity (d : ℕ) (beta : ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / outputPerturbAlpha d beta) * Real.exp (-beta * ‖b‖)

-- Induced output measure of Algorithm 1 given ERM minimizer fStar
noncomputable def outputPerturbMeasure (d : ℕ) (beta : ℝ)
    (fStar : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.volume.withDensity
    (fun f => ENNReal.ofReal (outputPerturbDensity d beta (f - fStar)))

-- Definitions 2 and 3: differential privacy on pairs of measures
def dpPairDef3 {α : Type*} [MeasurableSpace α] (eps : ℝ)
    (μ1 μ2 : MeasureTheory.Measure α) : Prop :=
  ∀ S : Set α, MeasurableSet S →
    ENNReal.ofReal (Real.exp (-eps)) * μ2 S ≤ μ1 S ∧
    μ1 S ≤ ENNReal.ofReal (Real.exp eps) * μ2 S

def dpPairDef2 {α : Type*} [MeasurableSpace α] (eps : ℝ)
    (μ1 μ2 : MeasureTheory.Measure α) : Prop :=
  ∀ S : Set α, MeasurableSet S →
    (μ2 S ≠ 0 → μ1 S / μ2 S ≤ ENNReal.ofReal (Real.exp eps)) ∧
    (μ1 S ≠ 0 → μ2 S / μ1 S ≤ ENNReal.ofReal (Real.exp eps))

-- Algorithm 2 parameters (Objective Perturbation)
noncomputable def objPerturbEpsPrime (n : ℕ) (lam eps c : ℝ) : ℝ :=
  eps - Real.log (1 + 2 * c / ((n : ℝ) * lam) + c ^ 2 / ((n : ℝ) ^ 2 * lam ^ 2))

noncomputable def objPerturbDelta (n : ℕ) (lam eps c : ℝ) : ℝ :=
  if 0 < objPerturbEpsPrime n lam eps c then 0
  else c / ((n : ℝ) * (Real.exp (eps / 4) - 1)) - lam

noncomputable def objPerturbBeta (n : ℕ) (lam eps c : ℝ) : ℝ :=
  (if 0 < objPerturbEpsPrime n lam eps c then objPerturbEpsPrime n lam eps c else eps / 2) / 2

-- Perturbed objective minimized by Algorithm 2 (eq:privobj + delta term)
noncomputable def objPerturbObj {n d : ℕ} (lam delta : ℝ)
    (N : EuclideanSpace ℝ (Fin d) → ℝ) (loss : ℝ → ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (b f : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ermObj lam N loss D f + (1 / (n : ℝ)) * inner ℝ b f + (delta / 2) * ‖f‖ ^ 2

-- Stationary map G(f) = b from eq:bf (inverse of Algorithm 2 minimizer map)
noncomputable def objPerturbMap {n d : ℕ} (lam delta : ℝ)
    (gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (dloss : ℝ → ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (f : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -((n : ℝ) * lam) • gradN f
    - ∑ i : Fin n, ((D i).2 * dloss ((D i).2 * inner ℝ f (D i).1)) • (D i).1
    - ((n : ℝ) * delta) • f

-- Deterministic minimizer selector for Algorithm 2 given noise vector b
noncomputable def objPerturbSol {n d : ℕ} (lam delta : ℝ)
    (N : EuclideanSpace ℝ (Fin d) → ℝ) (loss : ℝ → ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  @dite _ (∃! f, ∀ w, objPerturbObj lam delta N loss D b f ≤ objPerturbObj lam delta N loss D b w)
    (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 0)

-- Induced output measure of Algorithm 2
noncomputable def objPerturbMeasure {n d : ℕ} (lam delta beta : ℝ)
    (N : EuclideanSpace ℝ (Fin d) → ℝ) (loss : ℝ → ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
  (outputPerturbMeasure d beta 0).map (objPerturbSol lam delta N loss D)

-- Deterministic minimizer selector for non-private ERM (used by Algorithm 1)
noncomputable def ermSol {n d : ℕ} (lam : ℝ)
    (N : EuclideanSpace ℝ (Fin d) → ℝ) (loss : ℝ → ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) :=
  @dite _ (∃! f, ∀ w, ermObj lam N loss D f ≤ ermObj lam N loss D w)
    (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 0)

-- L2 regularizer N(f) = (1/2) * ||f||^2
noncomputable def l2Reg {d : ℕ} (f : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖f‖ ^ 2

-- Logistic loss (Section 3.4.1)
noncomputable def lrLoss (z : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-z))

-- Smooth hinge loss l_s (Section 3.4.2)
noncomputable def smoothHingeLoss (h z : ℝ) : ℝ :=
  if 1 + h < z then 0
  else if |1 - z| ≤ h then
    -((1 - z) ^ 4) / (16 * h ^ 3) + 3 * (1 - z) ^ 2 / (8 * h) + (1 - z) / 2 + 3 * h / 16
  else 1 - z

-- Huber loss l_Huber (eq:Huber)
noncomputable def huberLoss (h z : ℝ) : ℝ :=
  if 1 + h < z then 0
  else if |1 - z| ≤ h then
    (1 / (4 * h)) * (1 + h - z) ^ 2
  else 1 - z

-- Gamma(k, theta) density and measure (shape k : Nat, scale theta : Real)
noncomputable def gammaDensity (k : ℕ) (theta x : ℝ) : ℝ :=
  if 0 < x then
    x ^ (k - 1) * Real.exp (-x / theta) / ((Nat.factorial (k - 1) : ℝ) * theta ^ k)
  else 0

noncomputable def gammaMeasure (k : ℕ) (theta : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (gammaDensity k theta x))

-- Exponential(mean = theta) measure
noncomputable def expMeasure (theta : ℝ) : MeasureTheory.Measure ℝ :=
  gammaMeasure 1 theta

-- Expected loss L(f) and regularized expected loss J_bar(f) (Section 4)
noncomputable def expectedLoss {d : ℕ}
    (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (loss : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ p, loss (p.2 * inner ℝ f p.1) ∂P

noncomputable def regExpectedLoss {d : ℕ} (lam : ℝ)
    (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (loss : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d)) : ℝ :=
  expectedLoss P loss f + (lam / 2) * ‖f‖ ^ 2

-- Algorithm 1 output given data D and noise vector b
noncomputable def alg1Out {n d : ℕ} (lam : ℝ) (loss : ℝ → ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ermSol lam l2Reg loss D + b

-- Algorithm 2 output given data D and noise vector b
noncomputable def alg2Out {n d : ℕ} (lam eps c : ℝ) (loss : ℝ → ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  objPerturbSol lam (objPerturbDelta n lam eps c) l2Reg loss D b

-- Algorithm 3 feature map v(x; theta) = sqrt(2/Dproj) * [phi(x; theta_j)]
noncomputable def alg3Feature {d Dproj : ℕ} {Θ : Type*}
    (φ : EuclideanSpace ℝ (Fin d) → Θ → ℝ)
    (θ : Fin Dproj → Θ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin Dproj) :=
  (Real.sqrt (2 / (Dproj : ℝ))) • (WithLp.toLp 2 (fun j : Fin Dproj => φ x (θ j)))

-- Algorithm 3 dataset transform
noncomputable def alg3Dataset {n d Dproj : ℕ} {Θ : Type*}
    (φ : EuclideanSpace ℝ (Fin d) → Θ → ℝ)
    (θ : Fin Dproj → Θ)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    Fin n → EuclideanSpace ℝ (Fin Dproj) × ℝ :=
  fun i => (alg3Feature φ θ (D i).1, (D i).2)

-- Algorithm 3 joint output measure (f_priv, theta) when running Algorithm 1
noncomputable def alg3Alg1JointMeasure {n d Dproj : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (lam eps : ℝ) (N : EuclideanSpace ℝ (Fin Dproj) → ℝ) (loss : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → Θ → ℝ)
    (kbarMeas : MeasureTheory.Measure Θ)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin Dproj) × (Fin Dproj → Θ)) :=
  (MeasureTheory.Measure.pi (fun _ : Fin Dproj => kbarMeas)).bind
    (fun θ =>
      (outputPerturbMeasure Dproj ((n : ℝ) * lam * eps / 2)
        (ermSol lam N loss (alg3Dataset φ θ D))).map (fun f => (f, θ)))

-- Algorithm 4 (Parameter Tuning) exponential mechanism weights and discrete measure
noncomputable def tuneWeight {m : ℕ} (eps : ℝ) (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  Real.exp (-eps * z i / 2) / ∑ j : Fin m, Real.exp (-eps * z j / 2)

noncomputable def tuneMeasure {m : ℕ} (eps : ℝ) (z : Fin m → ℝ) :
    MeasureTheory.Measure (Fin m) :=
  ∑ i : Fin m, ENNReal.ofReal (tuneWeight eps z i) • MeasureTheory.Measure.dirac i

-- Mistake count of classifier f on validation block B
noncomputable def mistakeCount {F X Y : Type*} [DecidableEq Y] {s : ℕ}
    (pred : F → X → Y) (f : F) (B : Fin s → X × Y) : ℕ :=
  (Finset.univ.filter (fun j : Fin s => pred f (B j).1 ≠ (B j).2)).card

-- Algorithm 4 joint mechanism M outputting (f_1, ..., f_m, i)
noncomputable def tuneJointMeasure {m s : ℕ} {F X Y : Type*}
    [MeasurableSpace F] [DecidableEq Y]
    (eps : ℝ)
    (learners : Fin m → (Fin s → X × Y) → MeasureTheory.Measure F)
    (pred : F → X → Y)
    (blocks : Fin m → Fin s → X × Y)
    (valBlock : Fin s → X × Y) :
    MeasureTheory.Measure ((Fin m → F) × Fin m) :=
  (MeasureTheory.Measure.pi (fun j : Fin m => learners j (blocks j))).bind
    (fun fs =>
      (tuneMeasure eps (fun i : Fin m => (mistakeCount pred (fs i) valBlock : ℝ))).map
        (fun i => (fs, i)))

-- Algorithm 4 final output measure returning f_{i*}
noncomputable def tuneOutputMeasure {m s : ℕ} {F X Y : Type*}
    [MeasurableSpace F] [DecidableEq Y]
    (eps : ℝ)
    (learners : Fin m → (Fin s → X × Y) → MeasureTheory.Measure F)
    (pred : F → X → Y)
    (blocks : Fin m → Fin s → X × Y)
    (valBlock : Fin s → X × Y) :
    MeasureTheory.Measure F :=
  (tuneJointMeasure eps learners pred blocks valBlock).map (fun p => p.1 p.2)

-- Partitioned dataset adjacency: differing in at most one entry of one block
def partitionedAdjacent {m s : ℕ} {α : Type*}
    (blocks blocks' : Fin m → Fin s → α) (val val' : Fin s → α) : Prop :=
  ((∀ j : Fin m, blocks' j = blocks j) ∧ (∃ r : Fin s, ∀ t : Fin s, t ≠ r → val' t = val t)) ∨
  (val' = val ∧ ∃ k : Fin m, (∀ j : Fin m, j ≠ k → blocks' j = blocks j) ∧
    (∃ r : Fin s, ∀ t : Fin s, t ≠ r → blocks' k t = blocks k t))

-- ============================================================================
-- Section B: Formal statements of 18 numbered claims in arXiv:0912.0071
-- ============================================================================

-- Lemma 1 (lem:sensitivity)
def aux_claim_1 : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 0 < lam →
  ∀ (G g : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradG gradg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    (∀ f, HasGradientAt G (gradG f) f) →
    (∀ f, HasGradientAt g (gradg f) f) →
    stronglyConvex G lam →
    stronglyConvex (fun f => G f + g f) lam →
  ∀ (f1 f2 : EuclideanSpace ℝ (Fin d)),
    (∀ f, G f1 ≤ G f) →
    (∀ f, G f2 + g f2 ≤ G f + g f) →
    BddAbove (Set.range (fun f => ‖gradg f‖)) →
    ‖f1 - f2‖ ≤ (1 / lam) * sSup (Set.range (fun f => ‖gradg f‖))

-- Corollary 1 (cor:sensitivity)
def aux_claim_2 : Prop :=
  ∀ (n d : ℕ), 0 < n →
  ∀ (lam : ℝ), 0 < lam →
  ∀ (N : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (loss dloss : ℝ → ℝ),
    (∀ f, HasGradientAt N (gradN f) f) →
    stronglyConvex N 1 →
    ConvexOn ℝ Set.univ loss →
    (∀ z, HasDerivAt loss (dloss z) z) →
    (∀ z, |dloss z| ≤ 1) →
  ∀ (D D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
    validDataset D →
    validDataset D' →
    datasetAdjacent D D' →
    (∃! f1, ∀ f, ermObj lam N loss D f1 ≤ ermObj lam N loss D f) ∧
    (∃! f2, ∀ f, ermObj lam N loss D' f2 ≤ ermObj lam N loss D' f) ∧
    ∀ (f1 f2 : EuclideanSpace ℝ (Fin d)),
      (∀ f, ermObj lam N loss D f1 ≤ ermObj lam N loss D f) →
      (∀ f, ermObj lam N loss D' f2 ≤ ermObj lam N loss D' f) →
      ‖f1 - f2‖ ≤ 2 / ((n : ℝ) * lam)

-- Theorem 1 (thm:sensitivitypriv)
def aux_claim_3 : Prop :=
  ∀ (n d : ℕ), 0 < n →
  ∀ (lam eps : ℝ), 0 < lam → 0 < eps →
  ∀ (N : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (loss dloss : ℝ → ℝ),
    (∀ f, HasGradientAt N (gradN f) f) →
    stronglyConvex N 1 →
    ConvexOn ℝ Set.univ loss →
    (∀ z, HasDerivAt loss (dloss z) z) →
    (∀ z, |dloss z| ≤ 1) →
    let beta : ℝ := (n : ℝ) * lam * eps / 2
    MeasureTheory.Integrable
      (fun b : EuclideanSpace ℝ (Fin d) => Real.exp (-beta * ‖b‖))
      MeasureTheory.volume ∧
    0 < outputPerturbAlpha d beta ∧
    ∀ (D D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
      validDataset D →
      validDataset D' →
      datasetAdjacent D D' →
      (∃! f1, ∀ f, ermObj lam N loss D f1 ≤ ermObj lam N loss D f) ∧
      (∃! f2, ∀ f, ermObj lam N loss D' f2 ≤ ermObj lam N loss D' f) ∧
      ∀ (f1 f2 : EuclideanSpace ℝ (Fin d)),
        (∀ f, ermObj lam N loss D f1 ≤ ermObj lam N loss D f) →
        (∀ f, ermObj lam N loss D' f2 ≤ ermObj lam N loss D' f) →
        outputPerturbMeasure d beta f1 Set.univ = 1 ∧
        outputPerturbMeasure d beta f2 Set.univ = 1 ∧
        (∀ f : EuclideanSpace ℝ (Fin d),
          Real.exp (-eps) ≤
            outputPerturbDensity d beta (f - f1) / outputPerturbDensity d beta (f - f2) ∧
          outputPerturbDensity d beta (f - f1) / outputPerturbDensity d beta (f - f2) ≤
            Real.exp eps) ∧
        (∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S →
          ENNReal.ofReal (Real.exp (-eps)) * outputPerturbMeasure d beta f2 S ≤
            outputPerturbMeasure d beta f1 S ∧
          outputPerturbMeasure d beta f1 S ≤
            ENNReal.ofReal (Real.exp eps) * outputPerturbMeasure d beta f2 S ∧
          (outputPerturbMeasure d beta f2 S ≠ 0 →
            outputPerturbMeasure d beta f1 S / outputPerturbMeasure d beta f2 S ≤
              ENNReal.ofReal (Real.exp eps)))

-- Theorem 2 (thm:objectivepriv) [MAIN]
def aux_claim_4 : Prop :=
  ∀ (n d : ℕ), 0 < n →
  ∀ (lam eps c : ℝ), 0 < lam → 0 < eps → 0 ≤ c →
  ∀ (N : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessN : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (loss dloss ddloss : ℝ → ℝ),
    (∀ f, HasGradientAt N (gradN f) f) →
    (∀ f, HasFDerivAt gradN (hessN f) f) →
    stronglyConvex N 1 →
    ConvexOn ℝ Set.univ loss →
    (∀ z, HasDerivAt loss (dloss z) z) →
    (∀ z, HasDerivAt dloss (ddloss z) z) →
    (∀ z, |dloss z| ≤ 1) →
    (∀ z, |ddloss z| ≤ c) →
    let delta : ℝ := objPerturbDelta n lam eps c
    let beta : ℝ := objPerturbBeta n lam eps c
    0 < beta ∧
    0 < lam + delta ∧
    MeasureTheory.Integrable
      (fun b : EuclideanSpace ℝ (Fin d) => Real.exp (-beta * ‖b‖))
      MeasureTheory.volume ∧
    0 < outputPerturbAlpha d beta ∧
    ∀ (D D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
      validDataset D →
      validDataset D' →
      datasetAdjacent D D' →
      (∀ b, ∃! f, objPerturbMap lam delta gradN dloss D f = b ∧
        ∀ w, objPerturbObj lam delta N loss D b f ≤ objPerturbObj lam delta N loss D b w) ∧
      (∀ b, ∃! f, objPerturbMap lam delta gradN dloss D' f = b ∧
        ∀ w, objPerturbObj lam delta N loss D' b f ≤ objPerturbObj lam delta N loss D' b w) ∧
      let μ1 := objPerturbMeasure lam delta beta N loss D
      let μ2 := objPerturbMeasure lam delta beta N loss D'
      μ1 Set.univ = 1 ∧ μ2 Set.univ = 1 ∧
      dpPairDef3 eps μ1 μ2 ∧ dpPairDef2 eps μ1 μ2 ∧
      (∃ g1 g2 : EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ f, 0 < g1 f ∧ 0 < g2 f) ∧
        μ1 = MeasureTheory.volume.withDensity (fun f => ENNReal.ofReal (g1 f)) ∧
        μ2 = MeasureTheory.volume.withDensity (fun f => ENNReal.ofReal (g2 f)) ∧
        (∀ f, Real.exp (-eps) ≤ g1 f / g2 f ∧ g1 f / g2 f ≤ Real.exp eps))

-- Lemma 2 (lem:detlambda)
def aux_claim_5 : Prop :=
  ∀ (d : ℕ) (A E : Matrix (Fin d) (Fin d) ℂ),
    IsUnit A.det →
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' E)) ≤ 2 →
    ∃ l1 l2 : ℂ,
      (if d = 0 then l1 = 0 ∧ l2 = 0
       else if d = 1 then
         (A⁻¹ * E).charpoly = Polynomial.X - Polynomial.C l1 ∧ l2 = 0
       else
         (A⁻¹ * E).charpoly =
           Polynomial.X ^ (d - 2) * (Polynomial.X - Polynomial.C l1) *
             (Polynomial.X - Polynomial.C l2)) ∧
      ((A + E).det - A.det) / A.det = l1 + l2 + l1 * l2

-- Corollary 2 (cor:lr)
def aux_claim_6 : Prop :=
  ∀ (n d : ℕ), 0 < n →
  ∀ (lam eps : ℝ), 0 < lam → 0 < eps →
  ∀ (D D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
    validDataset D → validDataset D' → datasetAdjacent D D' →
    let beta1 : ℝ := (n : ℝ) * lam * eps / 2
    let f1 := ermSol lam l2Reg lrLoss D
    let f2 := ermSol lam l2Reg lrLoss D'
    let delta2 : ℝ := objPerturbDelta n lam eps (1 / 4)
    let beta2 : ℝ := objPerturbBeta n lam eps (1 / 4)
    let μ1 := objPerturbMeasure lam delta2 beta2 l2Reg lrLoss D
    let μ2 := objPerturbMeasure lam delta2 beta2 l2Reg lrLoss D'
    outputPerturbMeasure d beta1 f1 Set.univ = 1 ∧
    outputPerturbMeasure d beta1 f2 Set.univ = 1 ∧
    dpPairDef3 eps (outputPerturbMeasure d beta1 f1) (outputPerturbMeasure d beta1 f2) ∧
    dpPairDef2 eps (outputPerturbMeasure d beta1 f1) (outputPerturbMeasure d beta1 f2) ∧
    μ1 Set.univ = 1 ∧ μ2 Set.univ = 1 ∧
    dpPairDef3 eps μ1 μ2 ∧ dpPairDef2 eps μ1 μ2

-- Corollary 3 (cor:svm)
def aux_claim_7 : Prop :=
  ∀ (n d : ℕ), 0 < n →
  ∀ (lam eps h : ℝ), 0 < lam → 0 < eps → 0 < h →
  ∀ (D D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
    validDataset D → validDataset D' → datasetAdjacent D D' →
    let beta1 : ℝ := (n : ℝ) * lam * eps / 2
    let f1 := ermSol lam l2Reg (smoothHingeLoss h) D
    let f2 := ermSol lam l2Reg (smoothHingeLoss h) D'
    let c : ℝ := 3 / (4 * h)
    let delta2 : ℝ := objPerturbDelta n lam eps c
    let beta2 : ℝ := objPerturbBeta n lam eps c
    let μ1 := objPerturbMeasure lam delta2 beta2 l2Reg (smoothHingeLoss h) D
    let μ2 := objPerturbMeasure lam delta2 beta2 l2Reg (smoothHingeLoss h) D'
    outputPerturbMeasure d beta1 f1 Set.univ = 1 ∧
    outputPerturbMeasure d beta1 f2 Set.univ = 1 ∧
    dpPairDef3 eps (outputPerturbMeasure d beta1 f1) (outputPerturbMeasure d beta1 f2) ∧
    dpPairDef2 eps (outputPerturbMeasure d beta1 f1) (outputPerturbMeasure d beta1 f2) ∧
    μ1 Set.univ = 1 ∧ μ2 Set.univ = 1 ∧
    dpPairDef3 eps μ1 μ2 ∧ dpPairDef2 eps μ1 μ2

-- Corollary 4 (cor:huber)
def aux_claim_8 : Prop :=
  ∀ (n d : ℕ), 0 < n →
  ∀ (lam eps h : ℝ), 0 < lam → 0 < eps → 0 < h →
  ∀ (D D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
    validDataset D → validDataset D' → datasetAdjacent D D' →
    let c : ℝ := 1 / (2 * h)
    let delta2 : ℝ := objPerturbDelta n lam eps c
    let beta2 : ℝ := objPerturbBeta n lam eps c
    let μ1 := objPerturbMeasure lam delta2 beta2 l2Reg (huberLoss h) D
    let μ2 := objPerturbMeasure lam delta2 beta2 l2Reg (huberLoss h) D'
    μ1 Set.univ = 1 ∧ μ2 Set.univ = 1 ∧
    dpPairDef3 eps μ1 μ2

-- Lemma 4 (lem:gammaproperty)
def aux_claim_9 : Prop :=
  ∀ (k : ℕ), 0 < k →
  ∀ (theta delta : ℝ), 0 < theta → 0 < delta →
    gammaMeasure k theta =
      (MeasureTheory.Measure.pi (fun _ : Fin k => expMeasure theta)).map
        (fun x : Fin k → ℝ => ∑ i : Fin k, x i) ∧
    gammaMeasure k theta Set.univ = 1 ∧
    (gammaMeasure k theta).real (Set.Iio ((k : ℝ) * theta * Real.log ((k : ℝ) / delta))) ≥
      1 - delta

-- Lemma 3 (lem:trainerrorsens)
def aux_claim_10 : Prop :=
  ∀ (n d : ℕ), 0 < n →
  ∀ (lam eps c eta delta : ℝ), 0 < lam → 0 < eps → 0 ≤ c → 0 ≤ eta → 0 < delta →
  ∀ (N : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessN : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (loss dloss : ℝ → ℝ),
    (∀ f, HasGradientAt N (gradN f) f) →
    (∀ f, HasFDerivAt gradN (hessN f) f) →
    (∀ f, ‖hessN f‖ ≤ eta) →
    (∀ z, HasDerivAt loss (dloss z) z) →
    LipschitzWith c.toNNReal dloss →
  ∀ (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
    validDataset D →
  ∀ (fStar : EuclideanSpace ℝ (Fin d)),
    (∀ f, ermObj lam N loss D fStar ≤ ermObj lam N loss D f) →
    let beta : ℝ := (n : ℝ) * lam * eps / 2
    let bound : ℝ :=
      2 * (d : ℝ) ^ 2 * (c + lam * eta) * (Real.log ((d : ℝ) / delta)) ^ 2 /
        (lam ^ 2 * (n : ℝ) ^ 2 * eps ^ 2)
    (outputPerturbMeasure d beta fStar).real
      {f | ermObj lam N loss D f ≤ ermObj lam N loss D fStar + bound} ≥ 1 - delta

-- Theorem 3 (thm:sensaccuracy)
def aux_claim_11 : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (d n : ℕ), 0 < d → 0 < n →
  ∀ (epsg epsp delta c : ℝ), 0 < epsg → epsg < 1 → 0 < epsp → 0 < delta → delta < 1 / 2 →
    0 ≤ c →
  ∀ (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [MeasureTheory.IsProbabilityMeasure P],
    (∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1) →
  ∀ (loss dloss : ℝ → ℝ),
    ConvexOn ℝ Set.univ loss →
    (∀ z, HasDerivAt loss (dloss z) z) →
    (∀ z, |dloss z| ≤ 1) →
    LipschitzWith c.toNNReal dloss →
  ∀ (f0 : EuclideanSpace ℝ (Fin d)), f0 ≠ 0 →
    (n : ℝ) > C * max
      (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
      (max
        ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp))
        ((d : ℝ) * Real.log ((d : ℝ) / delta) * Real.sqrt c * ‖f0‖ ^ 2 /
          (epsg ^ ((3 : ℝ) / 2) * epsp))) →
    let lam : ℝ := epsg / ‖f0‖ ^ 2
    let beta : ℝ := (n : ℝ) * lam * epsp / 2
    ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (outputPerturbMeasure d beta 0)).real
      {p | expectedLoss P loss (alg1Out lam loss p.1 p.2) ≤ expectedLoss P loss f0 + epsg} ≥
      1 - 2 * delta

-- Lemma 5 (lem:trainerrorobj) -- AS PRINTED (has epsp instead of epsp' in denominator!)
def aux_claim_12 : Prop :=
  ∀ (n d : ℕ), 0 < n → 0 < d →
  ∀ (lam eps c delta : ℝ), 0 < lam → 0 < eps → 0 ≤ c → 0 < delta →
    0 < objPerturbEpsPrime n lam eps c →
  ∀ (N : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (loss dloss ddloss : ℝ → ℝ),
    (∀ f, HasGradientAt N (gradN f) f) →
    stronglyConvex N 1 →
    ConvexOn ℝ Set.univ loss →
    (∀ z, HasDerivAt loss (dloss z) z) →
    (∀ z, HasDerivAt dloss (ddloss z) z) →
    (∀ z, |dloss z| ≤ 1) →
    (∀ z, |ddloss z| ≤ c) →
  ∀ (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
    validDataset D →
  ∀ (fStar : EuclideanSpace ℝ (Fin d)),
    (∀ f, ermObj lam N loss D fStar ≤ ermObj lam N loss D f) →
    let beta : ℝ := objPerturbEpsPrime n lam eps c / 2
    let bound : ℝ :=
      4 * (d : ℝ) ^ 2 * (Real.log ((d : ℝ) / delta)) ^ 2 /
        (lam * (n : ℝ) ^ 2 * eps ^ 2)
    (objPerturbMeasure lam 0 beta N loss D).real
      {f | ermObj lam N loss D f ≤ ermObj lam N loss D fStar + bound} ≥ 1 - delta

-- Theorem 4 (thm:objaccuracy)
def aux_claim_13 : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (d n : ℕ), 0 < d → 0 < n →
  ∀ (epsg epsp delta c : ℝ), 0 < epsg → 0 < epsp → 0 < delta → delta < 1 / 2 → 0 ≤ c →
  ∀ (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [MeasureTheory.IsProbabilityMeasure P],
    (∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1) →
  ∀ (loss dloss ddloss : ℝ → ℝ),
    ConvexOn ℝ Set.univ loss →
    (∀ z, HasDerivAt loss (dloss z) z) →
    (∀ z, HasDerivAt dloss (ddloss z) z) →
    (∀ z, |dloss z| ≤ 1) →
    (∀ z, |ddloss z| ≤ c) →
  ∀ (f0 : EuclideanSpace ℝ (Fin d)), f0 ≠ 0 →
    (n : ℝ) > C * max
      (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
      (max
        (c * ‖f0‖ ^ 2 / (epsg * epsp))
        ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp))) →
    let lam : ℝ := epsg / ‖f0‖ ^ 2
    let beta : ℝ := objPerturbBeta n lam epsp c
    ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (outputPerturbMeasure d beta 0)).real
      {p | expectedLoss P loss (alg2Out lam epsp c loss p.1 p.2) ≤
        expectedLoss P loss f0 + epsg} ≥ 1 - 2 * delta

-- Corollary 5 (cor:accuracylr)
def aux_claim_14 : Prop :=
  (∃ C1 : ℝ, 0 < C1 ∧
    ∀ (d n : ℕ), 0 < d → 0 < n →
    ∀ (epsg epsp delta : ℝ), 0 < epsg → epsg < 1 → 0 < epsp → 0 < delta → delta < 1 / 2 →
    ∀ (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
      [MeasureTheory.IsProbabilityMeasure P],
      (∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1) →
    ∀ (f0 : EuclideanSpace ℝ (Fin d)), f0 ≠ 0 →
      (n : ℝ) > C1 * max
        (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
        (max
          ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp))
          ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ ^ 2 /
            (epsg ^ ((3 : ℝ) / 2) * epsp))) →
      let lam : ℝ := epsg / ‖f0‖ ^ 2
      let beta : ℝ := (n : ℝ) * lam * epsp / 2
      ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (outputPerturbMeasure d beta 0)).real
        {p | expectedLoss P lrLoss (alg1Out lam lrLoss p.1 p.2) ≤
          expectedLoss P lrLoss f0 + epsg} ≥ 1 - delta) ∧
  (∃ C2 : ℝ, 0 < C2 ∧
    ∀ (d n : ℕ), 0 < d → 0 < n →
    ∀ (epsg epsp delta : ℝ), 0 < epsg → 0 < epsp → 0 < delta → delta < 1 / 2 →
    ∀ (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
      [MeasureTheory.IsProbabilityMeasure P],
      (∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1) →
    ∀ (f0 : EuclideanSpace ℝ (Fin d)), f0 ≠ 0 →
      (n : ℝ) > C2 * max
        (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
        (max
          (‖f0‖ ^ 2 / (epsg * epsp))
          ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp))) →
      let lam : ℝ := epsg / ‖f0‖ ^ 2
      let beta : ℝ := objPerturbBeta n lam epsp (1 / 4)
      ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (outputPerturbMeasure d beta 0)).real
        {p | expectedLoss P lrLoss (alg2Out lam epsp (1 / 4) lrLoss p.1 p.2) ≤
          expectedLoss P lrLoss f0 + epsg} ≥ 1 - delta)

-- Corollary 6 (cor:accuracysvm)
-- Part 2 proves both the intended parameter c = 1/(2h) for all h > 0
-- and the printed parameter c = 1/4 for 0 < h <= 1 (see meta.json plain note on L1608).
def aux_claim_15 : Prop :=
  (∃ C1 : ℝ, 0 < C1 ∧
    ∀ (d n : ℕ), 0 < d → 0 < n →
    ∀ (epsg epsp delta h : ℝ),
      0 < epsg → epsg < 1 → 0 < epsp → 0 < delta → delta < 1 / 2 → 0 < h →
    ∀ (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
      [MeasureTheory.IsProbabilityMeasure P],
      (∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1) →
    ∀ (f0 : EuclideanSpace ℝ (Fin d)), f0 ≠ 0 →
      (n : ℝ) > C1 * max
        (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
        (max
          ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp))
          ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ ^ 2 /
            (Real.sqrt h * epsg ^ ((3 : ℝ) / 2) * epsp))) →
      let lam : ℝ := epsg / ‖f0‖ ^ 2
      let beta : ℝ := (n : ℝ) * lam * epsp / 2
      ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (outputPerturbMeasure d beta 0)).real
        {p | expectedLoss P (huberLoss h) (alg1Out lam (huberLoss h) p.1 p.2) ≤
          expectedLoss P (huberLoss h) f0 + epsg} ≥ 1 - delta) ∧
  (∃ C2 : ℝ, 0 < C2 ∧
    ∀ (d n : ℕ), 0 < d → 0 < n →
    ∀ (epsg epsp delta h : ℝ),
      0 < epsg → 0 < epsp → 0 < delta → delta < 1 / 2 → 0 < h →
    ∀ (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
      [MeasureTheory.IsProbabilityMeasure P],
      (∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1) →
    ∀ (f0 : EuclideanSpace ℝ (Fin d)), f0 ≠ 0 →
      (n : ℝ) > C2 * max
        (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
        (max
          (‖f0‖ ^ 2 / (h * epsg * epsp))
          ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp))) →
      let lam : ℝ := epsg / ‖f0‖ ^ 2
      let c : ℝ := 1 / (2 * h)
      let beta : ℝ := objPerturbBeta n lam epsp c
      ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (outputPerturbMeasure d beta 0)).real
        {p | expectedLoss P (huberLoss h) (alg2Out lam epsp c (huberLoss h) p.1 p.2) ≤
          expectedLoss P (huberLoss h) f0 + epsg} ≥ 1 - delta ∧
      (h ≤ 1 →
        let betaP : ℝ := objPerturbBeta n lam epsp (1 / 4)
        ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (outputPerturbMeasure d betaP 0)).real
          {p | expectedLoss P (huberLoss h) (alg2Out lam epsp (1 / 4) (huberLoss h) p.1 p.2) ≤
            expectedLoss P (huberLoss h) f0 + epsg} ≥ 1 - delta))

-- Theorem 5 (thm:ker:priv) -- AS PRINTED (Algorithm 3 scaling sqrt(2/D) can exceed unit ball!)
def aux_claim_16 : Prop :=
  ∀ (n d Dproj : ℕ), 0 < n → 0 < d → 0 < Dproj →
  ∀ (lam eps zeta : ℝ), 0 < lam → 0 < eps → 0 < zeta →
  ∀ (Θ : Type) [MeasurableSpace Θ]
    (kbarMeas : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure kbarMeas]
    (kbar : Θ → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → Θ → ℝ),
    (∃ B : ℝ, ∀ θ, 0 ≤ kbar θ ∧ kbar θ ≤ B) →
    (∀ x x' h, k (x + h) (x' + h) = k x x') →
    (∀ (m : ℕ) (xs : Fin m → EuclideanSpace ℝ (Fin d)) (cs : Fin m → ℝ),
      0 ≤ ∑ i : Fin m, ∑ j : Fin m, cs i * cs j * k (xs i) (xs j)) →
    (∀ x x', k x x' = ∫ θ, φ x θ * φ x' θ ∂kbarMeas) →
    (∀ x θ, ‖x‖ ≤ 1 → |φ x θ| ≤ zeta) →
    (∀ x, Measurable (fun θ => φ x θ)) →
  ∀ (loss dloss ddloss : ℝ → ℝ),
    (∀ z, 0 ≤ loss z) →
    ConvexOn ℝ Set.univ loss →
    (∀ z, HasDerivAt loss (dloss z) z) →
    (∀ z, HasDerivAt dloss (ddloss z) z) →
    (∀ z, |dloss z| ≤ 1) →
    (∀ z, |ddloss z| ≤ 1 / 4) →
  ∀ (D D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
    validDataset D → validDataset D' → datasetAdjacent D D' →
    dpPairDef3 eps
      (alg3Alg1JointMeasure (Dproj := Dproj) lam eps l2Reg loss φ kbarMeas D)
      (alg3Alg1JointMeasure (Dproj := Dproj) lam eps l2Reg loss φ kbarMeas D')

-- Theorem 8 (thm:tune:priv)
def aux_claim_17 : Prop :=
  ∀ (m s : ℕ), 0 < m → 0 < s →
  ∀ (eps : ℝ), 0 < eps →
  ∀ (F X Y : Type*) [MeasurableSpace F] [DecidableEq Y]
    (learners : Fin m → (Fin s → X × Y) → MeasureTheory.Measure F)
    (pred : F → X → Y),
    (∀ j B, MeasureTheory.IsProbabilityMeasure (learners j B)) →
    (∀ (B : Fin s → X × Y), Measurable (fun f : F => mistakeCount pred f B)) →
    (∀ j B B', (∃ r : Fin s, ∀ t : Fin s, t ≠ r → B' t = B t) →
      dpPairDef3 eps (learners j B) (learners j B') ∧
      dpPairDef2 eps (learners j B) (learners j B')) →
  ∀ (blocks blocks' : Fin m → Fin s → X × Y) (val val' : Fin s → X × Y),
    partitionedAdjacent blocks blocks' val val' →
    let μ1 := tuneJointMeasure eps learners pred blocks val
    let μ2 := tuneJointMeasure eps learners pred blocks' val'
    let ν1 := tuneOutputMeasure eps learners pred blocks val
    let ν2 := tuneOutputMeasure eps learners pred blocks' val'
    μ1 Set.univ = 1 ∧ μ2 Set.univ = 1 ∧
    ν1 Set.univ = 1 ∧ ν2 Set.univ = 1 ∧
    dpPairDef3 eps μ1 μ2 ∧ dpPairDef2 eps μ1 μ2 ∧
    dpPairDef3 eps ν1 ν2 ∧ dpPairDef2 eps ν1 ν2

-- Theorem 9 (thm:tune:err)

-- === MODULE: M01_Base.lean ===
def aux_claim_18 : Prop :=
  ∀ (m : ℕ) (hm : 0 < m),
  ∀ (eps delta : ℝ), 0 < eps → 0 < delta →
  ∀ (z : Fin m → ℝ),
    let zMin : ℝ := Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ z
    tuneMeasure eps z Set.univ = 1 ∧
    (tuneMeasure eps z).real {i : Fin m | z i ≤ zMin + 2 * Real.log ((m : ℝ) / delta) / eps} ≥
      1 - delta

-- ============================================================================
-- Section C: Block 1 - Output Perturbation (aux_claim_1, aux_claim_2, aux_claim_3)
-- ============================================================================

lemma grad_eq_zero_of_isMin {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {g f : EuclideanSpace ℝ (Fin d)}
    (hH : HasGradientAt H g f)
    (hmin : ∀ x, H f ≤ H x) : g = 0 := by
  have hloc : IsLocalMin H f := Filter.Eventually.of_forall hmin
  have hf0 : fderiv ℝ H f = 0 := hloc.fderiv_eq_zero
  have hf1 : fderiv ℝ H f = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g :=
    (hasGradientAt_iff_hasFDerivAt.mp hH).fderiv
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) g = 0 := by
    rw [← hf1, hf0]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective (by simpa using hdual)

lemma stronglyConvex_firstOrder {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ}
    (hH : ∀ f, HasGradientAt H (gradH f) f)
    (hsc : stronglyConvex H lam)
    (f1 f2 : EuclideanSpace ℝ (Fin d)) :
    H f1 + inner ℝ (gradH f1) (f2 - f1) + (lam / 2) * ‖f2 - f1‖ ^ 2 ≤ H f2 := by
  let v := f2 - f1
  let line : ℝ → EuclideanSpace ℝ (Fin d) := fun t => f1 + t • v
  have hline : HasDerivAt line v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    simpa [line, one_smul] using h1.const_add f1
  have hcomp : HasDerivAt (fun t : ℝ => H (line t)) (inner ℝ (gradH f1) v) 0 := by
    have hf : HasFDerivAt H (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradH f1))
        (line 0) := by
      simpa [line] using (hasGradientAt_iff_hasFDerivAt.mp (hH f1))
    have hcomp0 : HasFDerivAt (fun t : ℝ => H (line t))
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradH f1)).comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v)) 0 :=
      hf.comp 0 hline.hasFDerivAt
    have heq :
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradH f1)).comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v) =
        ContinuousLinearMap.toSpanSingleton ℝ (inner ℝ (gradH f1) v) := by
      ext
      simp [InnerProductSpace.toDual_apply_apply]
    rw [heq] at hcomp0
    exact hasDerivAt_iff_hasFDerivAt.mpr hcomp0
  have htend_lhs :
      Filter.Tendsto (fun t : ℝ => t⁻¹ * (H (line t) - H f1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ (gradH f1) v)) := by
    have h0 := hcomp.tendsto_slope_zero_right
    simpa [line, smul_eq_mul] using h0
  have htend_rhs :
      Filter.Tendsto (fun t : ℝ => H f2 - H f1 - (1 / 2 : ℝ) * lam * (1 - t) * ‖v‖ ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (H f2 - H f1 - (lam / 2) * ‖v‖ ^ 2)) := by
    have hc : Continuous (fun t : ℝ => H f2 - H f1 - (1 / 2 : ℝ) * lam * (1 - t) * ‖v‖ ^ 2) :=
      by fun_prop
    have h1 := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    convert h1 using 1
    ring_nf
  have hle_ev :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        t⁻¹ * (H (line t) - H f1) ≤ H f2 - H f1 - (1 / 2 : ℝ) * lam * (1 - t) * ‖v‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have hconv := hsc t ht.1 ht.2 f2 f1
    have hpt : t • f2 + (1 - t) • f1 = line t := by
      simp only [line, v, smul_sub, sub_smul, one_smul]
      abel
    rw [hpt] at hconv
    have hsub : H (line t) - H f1 ≤
        t * (H f2 - H f1 - (1 / 2 : ℝ) * lam * (1 - t) * ‖v‖ ^ 2) := by
      dsimp only [v]
      linarith
    have hpos : 0 < t := ht.1
    calc
      t⁻¹ * (H (line t) - H f1)
          ≤ t⁻¹ * (t * (H f2 - H f1 - (1 / 2 : ℝ) * lam * (1 - t) * ‖v‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hpos.le)
      _ = H f2 - H f1 - (1 / 2 : ℝ) * lam * (1 - t) * ‖v‖ ^ 2 := by
            field_simp [hpos.ne']
  have hlim : inner ℝ (gradH f1) v ≤ H f2 - H f1 - (lam / 2) * ‖v‖ ^ 2 :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs hle_ev
  dsimp only [v] at hlim
  linarith

lemma stronglyConvex_monotone {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ}
    (hH : ∀ f, HasGradientAt H (gradH f) f)
    (hsc : stronglyConvex H lam)
    (f1 f2 : EuclideanSpace ℝ (Fin d)) :
    lam * ‖f1 - f2‖ ^ 2 ≤ inner ℝ (gradH f1 - gradH f2) (f1 - f2) := by
  have h12 := stronglyConvex_firstOrder hH hsc f1 f2
  have h21 := stronglyConvex_firstOrder hH hsc f2 f1
  have hnorm : ‖f2 - f1‖ = ‖f1 - f2‖ := norm_sub_rev f2 f1
  rw [hnorm] at h12
  have hinner :
      inner ℝ (gradH f1 - gradH f2) (f1 - f2) =
        -(inner ℝ (gradH f1) (f2 - f1) + inner ℝ (gradH f2) (f1 - f2)) := by
    have ha : f2 - f1 = -(f1 - f2) := (neg_sub f1 f2).symm
    rw [ha, inner_neg_right, inner_sub_left]
    ring
  linarith

lemma hasGradientAt_add_fn {d : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → ℝ} {gF gG f : EuclideanSpace ℝ (Fin d)}
    (hF : HasGradientAt F gF f) (hG : HasGradientAt G gG f) :
    HasGradientAt (fun x => F x + G x) (gF + gG) f := by
  have h : HasFDerivAt (fun x => F x + G x)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gF + gG)) f := by
    convert HasFDerivAt.fun_add hF.hasFDerivAt hG.hasFDerivAt using 1
    exact map_add _ gF gG
  exact h

lemma hasGradientAt_sub_fn {d : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → ℝ} {gF gG f : EuclideanSpace ℝ (Fin d)}
    (hF : HasGradientAt F gF f) (hG : HasGradientAt G gG f) :
    HasGradientAt (fun x => F x - G x) (gF - gG) f := by
  have h : HasFDerivAt (fun x => F x - G x)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gF - gG)) f := by
    convert HasFDerivAt.fun_sub hF.hasFDerivAt hG.hasFDerivAt using 1
    exact map_sub _ gF gG
  exact h

lemma hasGradientAt_const_mul_fn {d : ℕ} (c : ℝ)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {gF f : EuclideanSpace ℝ (Fin d)}
    (hF : HasGradientAt F gF f) :
    HasGradientAt (fun x => c * F x) (c • gF) f := by
  rw [hasGradientAt_iff_hasFDerivAt] at hF ⊢
  simpa [map_smul] using hF.const_mul c

lemma hasGradientAt_l2Reg {d : ℕ} (f : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt l2Reg f f := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hid : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) f := hasFDerivAt_id f
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => inner ℝ x x)
      (((innerSL ℝ f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).comp (ContinuousLinearMap.id ℝ _) +
        ((innerSL ℝ f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).comp (ContinuousLinearMap.id ℝ _)) f :=
    (hid.inner ℝ hid).congr_fderiv (by ext v; simp [real_inner_comm])
  have h2 : (fun x : EuclideanSpace ℝ (Fin d) => inner ℝ x x) =
      (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) := by
    ext x; exact real_inner_self_eq_norm_sq x
  rw [h2] at h1
  exact (h1.const_mul (1 / 2 : ℝ)).congr_fderiv (by
    ext v; simp [InnerProductSpace.toDual_apply_apply]; ring)

lemma stronglyConvex_l2Reg {d : ℕ} :
    stronglyConvex (@l2Reg d) 1 := by
  intro a ha0 ha1 f g
  dsimp only [l2Reg]
  have h1 : ‖a • f + (1 - a) • g‖ ^ 2 =
      a ^ 2 * ‖f‖ ^ 2 + 2 * a * (1 - a) * inner ℝ f g + (1 - a) ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ha0, abs_of_pos (by linarith : 0 < 1 - a),
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have h2 : ‖f - g‖ ^ 2 = ‖f‖ ^ 2 - 2 * inner ℝ f g + ‖g‖ ^ 2 := norm_sub_sq_real f g
  rw [h1, h2]
  linarith

lemma stronglyConvex_add_fn {d : ℕ} {l1 l2 : ℝ}
    {F G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : stronglyConvex F l1) (hG : stronglyConvex G l2) :
    stronglyConvex (fun f => F f + G f) (l1 + l2) := by
  intro a ha0 ha1 f g
  have h1 := hF a ha0 ha1 f g
  have h2 := hG a ha0 ha1 f g
  simp only [smul_eq_mul] at h1 h2 ⊢
  linarith

lemma stronglyConvex_const_mul {d : ℕ} {c l : ℝ} (hc : 0 ≤ c)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : stronglyConvex F l) :
    stronglyConvex (fun f => c * F f) (c * l) := by
  intro a ha0 ha1 f g
  have h1 := mul_le_mul_of_nonneg_left (hF a ha0 ha1 f g) hc
  simp only [smul_eq_mul] at h1 ⊢
  linarith

lemma stronglyConvex_linear {d : ℕ} (b : EuclideanSpace ℝ (Fin d)) :
    stronglyConvex (fun f => inner ℝ b f) 0 := by
  intro a _ _ f g
  dsimp only
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  linarith

lemma sensitivity_pointwise {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {G g : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG gradg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG : ∀ f, HasGradientAt G (gradG f) f)
    (hg : ∀ f, HasGradientAt g (gradg f) f)
    (hscG : stronglyConvex G lam)
    {f1 f2 : EuclideanSpace ℝ (Fin d)}
    (hf1 : ∀ f, G f1 ≤ G f)
    (hf2 : ∀ f, G f2 + g f2 ≤ G f + g f) :
    ‖f1 - f2‖ ≤ (1 / lam) * ‖gradg f2‖ := by
  have hg1 : gradG f1 = 0 := grad_eq_zero_of_isMin (hG f1) hf1
  have hGg2 : HasGradientAt (fun f => G f + g f) (gradG f2 + gradg f2) f2 :=
    hasGradientAt_add_fn (hG f2) (hg f2)
  have hg2 : gradG f2 + gradg f2 = 0 :=
    grad_eq_zero_of_isMin (H := fun f => G f + g f) hGg2 hf2
  have hdiff : gradG f1 - gradG f2 = gradg f2 := by
    have hneg : gradG f2 = -gradg f2 := eq_neg_of_add_eq_zero_left hg2
    rw [hg1, hneg, zero_sub, neg_neg]
  have hmono := stronglyConvex_monotone hG hscG f1 f2
  rw [hdiff] at hmono
  have hcs : inner ℝ (gradg f2) (f1 - f2) ≤ ‖gradg f2‖ * ‖f1 - f2‖ :=
    real_inner_le_norm (gradg f2) (f1 - f2)
  have hineq : lam * ‖f1 - f2‖ ^ 2 ≤ ‖gradg f2‖ * ‖f1 - f2‖ := hmono.trans hcs
  by_cases h0 : ‖f1 - f2‖ = 0
  · rw [h0]
    exact mul_nonneg (one_div_nonneg.mpr hlam.le) (norm_nonneg _)
  · have hpos : 0 < ‖f1 - f2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hstep : lam * ‖f1 - f2‖ ≤ ‖gradg f2‖ := by
      have hmul : (lam * ‖f1 - f2‖) * ‖f1 - f2‖ ≤ ‖gradg f2‖ * ‖f1 - f2‖ := by
        simpa [sq, mul_assoc] using hineq
      exact le_of_mul_le_mul_right hmul hpos
    have hres : ‖f1 - f2‖ ≤ ‖gradg f2‖ / lam := (le_div_iff₀' hlam).mpr hstep
    simpa [div_eq_inv_mul] using hres

lemma stronglyConvex_existsUnique_min {d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hH : ∀ f, HasGradientAt H (gradH f) f)
    (hsc : stronglyConvex H lam) :
    ∃! fStar, ∀ f, H fStar ≤ H f := by
  let R : ℝ := 2 * ‖gradH 0‖ / lam + 1
  have hR_nonneg : 0 ≤ R := by
    have : 0 ≤ 2 * ‖gradH 0‖ / lam := div_nonneg (by positivity) hlam.le
    linarith
  have hcont : Continuous H :=
    continuous_iff_continuousAt.mpr (fun f => (hasGradientAt_iff_hasFDerivAt.mp (hH f)).continuousAt)
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_nonneg⟩
  obtain ⟨fStar, hfStar_mem, hfStar_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hglobal : ∀ f, H fStar ≤ H f := by
    intro f
    by_cases hf : f ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · exact hfStar_min hf
    · have hgt : R < ‖f‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hf
      have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 R :=
        Metric.mem_closedBall_self hR_nonneg
      have hfo := stronglyConvex_firstOrder hH hsc 0 f
      simp only [sub_zero] at hfo
      have hcs : -(‖gradH 0‖ * ‖f‖) ≤ inner ℝ (gradH 0) f := by
        have h1 : inner ℝ (-gradH 0) f ≤ ‖-gradH 0‖ * ‖f‖ := real_inner_le_norm (-gradH 0) f
        rw [inner_neg_left, norm_neg] at h1
        linarith
      have hposf : 0 < ‖f‖ := lt_of_le_of_lt hR_nonneg hgt
      have hquad : ‖gradH 0‖ < (lam / 2) * ‖f‖ := by
        have h1 : 2 * ‖gradH 0‖ / lam < ‖f‖ := by linarith
        have h2 : 2 * ‖gradH 0‖ < lam * ‖f‖ := (div_lt_iff₀' hlam).mp h1
        linarith
      have hgain : 0 < ‖f‖ * ((lam / 2) * ‖f‖ - ‖gradH 0‖) :=
        mul_pos hposf (sub_pos.mpr hquad)
      have hH0_lt : H 0 < H f := by nlinarith
      exact (hfStar_min h0_mem).trans hH0_lt.le
  refine ⟨fStar, hglobal, ?_⟩
  intro y hy
  have hgrad : gradH fStar = 0 := grad_eq_zero_of_isMin (hH fStar) hglobal
  have hfo := stronglyConvex_firstOrder hH hsc fStar y
  rw [hgrad, inner_zero_left, add_zero] at hfo
  have hle : H y ≤ H fStar := hy fStar
  have hsq_le : (lam / 2) * ‖y - fStar‖ ^ 2 ≤ 0 := by linarith
  have hsq_eq : ‖y - fStar‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hsq_le (by linarith)) (sq_nonneg _)
  have hn_eq : ‖y - fStar‖ = 0 := sq_eq_zero_iff.mp hsq_eq
  exact sub_eq_zero.mp (norm_eq_zero.mp hn_eq)

theorem aux_prove_claim_1 : aux_claim_1 := by
  intro d lam hlam G g gradG gradg hG hg hscG _hscGg f1 f2 hf1 hf2 hbdd
  have hpt : ‖f1 - f2‖ ≤ (1 / lam) * ‖gradg f2‖ :=
    sensitivity_pointwise hlam hG hg hscG hf1 hf2
  have hsup : ‖gradg f2‖ ≤ sSup (Set.range (fun f => ‖gradg f‖)) :=
    le_csSup hbdd (Set.mem_range_self f2)
  exact hpt.trans (mul_le_mul_of_nonneg_left hsup (one_div_nonneg.mpr hlam.le))

lemma hasGradientAt_loss_term {d : ℕ}
    {loss dloss : ℝ → ℝ} (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (x : EuclideanSpace ℝ (Fin d)) (y : ℝ) (f : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin d) => loss (y * inner ℝ w x))
      ((y * dloss (y * inner ℝ f x)) • x) f := by
  have hinner : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => inner ℝ w x)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x) f := by
    have hfun : (fun w : EuclideanSpace ℝ (Fin d) => inner ℝ w x) =
        fun w => InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x w := by
      ext w
      simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [hfun]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x).hasFDerivAt
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => y * inner ℝ w x)
      (y • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x) f :=
    hinner.const_mul y
  have hcomp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => loss (y * inner ℝ w x))
      ((dloss (y * inner ℝ f x)) • (y • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x))
      f :=
    (hloss (y * inner ℝ f x)).comp_hasFDerivAt f hlin
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hcomp using 1
  ext w
  simp [InnerProductSpace.toDual_apply_apply, mul_comm, mul_assoc, mul_left_comm]

lemma ermObj_hasGradientAt {n d : ℕ} (lam : ℝ)
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {loss dloss : ℝ → ℝ}
    (hN : ∀ f, HasGradientAt N (gradN f) f)
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (f : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (ermObj lam N loss D)
      ((1 / (n : ℝ)) • ∑ i : Fin n, ((D i).2 * dloss ((D i).2 * inner ℝ f (D i).1)) • (D i).1 +
        lam • gradN f) f := by
  have hsum :
      HasGradientAt
        (fun w : EuclideanSpace ℝ (Fin d) =>
          ∑ i : Fin n, loss ((D i).2 * inner ℝ w (D i).1))
        (∑ i : Fin n, ((D i).2 * dloss ((D i).2 * inner ℝ f (D i).1)) • (D i).1) f := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hterms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => loss ((D i).2 * inner ℝ w (D i).1))
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
            (((D i).2 * dloss ((D i).2 * inner ℝ f (D i).1)) • (D i).1)) f :=
      fun i _ => hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_loss_term hloss (D i).1 (D i).2 f)
    have h := HasFDerivAt.fun_sum hterms
    convert h using 1
    simp [map_sum]
  have hscaled := hasGradientAt_const_mul_fn (1 / (n : ℝ)) hsum
  have hreg := hasGradientAt_const_mul_fn lam (hN f)
  exact hasGradientAt_add_fn hscaled hreg

lemma ermObj_stronglyConvex {n d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    {loss : ℝ → ℝ}
    (hscN : stronglyConvex N 1)
    (hconv : ConvexOn ℝ Set.univ loss)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    stronglyConvex (ermObj lam N loss D) lam := by
  intro a ha0 ha1 f g
  have hsum_le :
      ∑ i : Fin n, loss ((D i).2 * inner ℝ (a • f + (1 - a) • g) (D i).1) ≤
        ∑ i : Fin n,
          (a * loss ((D i).2 * inner ℝ f (D i).1) +
            (1 - a) * loss ((D i).2 * inner ℝ g (D i).1)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hlin :
        (D i).2 * inner ℝ (a • f + (1 - a) • g) (D i).1 =
          a * ((D i).2 * inner ℝ f (D i).1) + (1 - a) * ((D i).2 * inner ℝ g (D i).1) := by
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      ring
    rw [hlin]
    simpa [smul_eq_mul] using
      hconv.2 (Set.mem_univ ((D i).2 * inner ℝ f (D i).1))
        (Set.mem_univ ((D i).2 * inner ℝ g (D i).1)) ha0.le (by linarith) (by ring)
  have hsum_eq :
      ∑ i : Fin n,
        (a * loss ((D i).2 * inner ℝ f (D i).1) +
          (1 - a) * loss ((D i).2 * inner ℝ g (D i).1)) =
        a * ∑ i : Fin n, loss ((D i).2 * inner ℝ f (D i).1) +
          (1 - a) * ∑ i : Fin n, loss ((D i).2 * inner ℝ g (D i).1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum_eq] at hsum_le
  have h1 :
      (1 / (n : ℝ)) * ∑ i : Fin n, loss ((D i).2 * inner ℝ (a • f + (1 - a) • g) (D i).1) ≤
        (1 / (n : ℝ)) *
          (a * ∑ i : Fin n, loss ((D i).2 * inner ℝ f (D i).1) +
            (1 - a) * ∑ i : Fin n, loss ((D i).2 * inner ℝ g (D i).1)) :=
    mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hN_le := hscN a ha0 ha1 f g
  have h2 :
      lam * N (a • f + (1 - a) • g) ≤
        lam * (a * N f + (1 - a) * N g - (1 / 2 : ℝ) * 1 * a * (1 - a) * ‖f - g‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hN_le hlam.le
  dsimp only [ermObj]
  linarith

lemma ermObj_sensitivity_bound {n d : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam)
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {loss dloss : ℝ → ℝ}
    (hN : ∀ f, HasGradientAt N (gradN f) f)
    (hscN : stronglyConvex N 1)
    (hconv : ConvexOn ℝ Set.univ loss)
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (hlip : ∀ z, |dloss z| ≤ 1)
    {D D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ}
    (hD : validDataset D)
    (hD' : validDataset D')
    (hadj : datasetAdjacent D D')
    {f1 f2 : EuclideanSpace ℝ (Fin d)}
    (hf1 : ∀ f, ermObj lam N loss D f1 ≤ ermObj lam N loss D f)
    (hf2 : ∀ f, ermObj lam N loss D' f2 ≤ ermObj lam N loss D' f) :
    ‖f1 - f2‖ ≤ 2 / ((n : ℝ) * lam) := by
  obtain ⟨k, hk⟩ := hadj
  let G : EuclideanSpace ℝ (Fin d) → ℝ := ermObj lam N loss D
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun f =>
    (1 / (n : ℝ)) *
      (loss ((D' k).2 * inner ℝ f (D' k).1) - loss ((D k).2 * inner ℝ f (D k).1))
  have hGg_eq : ∀ f, G f + g f = ermObj lam N loss D' f := by
    intro f
    have hdiff :
        ∑ i : Fin n, loss ((D' i).2 * inner ℝ f (D' i).1) -
          ∑ i : Fin n, loss ((D i).2 * inner ℝ f (D i).1) =
        loss ((D' k).2 * inner ℝ f (D' k).1) - loss ((D k).2 * inner ℝ f (D k).1) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · intro i _ hik; rw [hk i hik, sub_self]
      · intro h; exact (h (Finset.mem_univ k)).elim
    dsimp only [G, g, ermObj]
    rw [← hdiff]
    ring
  let gradG := fun f =>
    (1 / (n : ℝ)) • ∑ i : Fin n, ((D i).2 * dloss ((D i).2 * inner ℝ f (D i).1)) • (D i).1 +
      lam • gradN f
  let gradg := fun f =>
    (1 / (n : ℝ)) •
      (((D' k).2 * dloss ((D' k).2 * inner ℝ f (D' k).1)) • (D' k).1 -
        ((D k).2 * dloss ((D k).2 * inner ℝ f (D k).1)) • (D k).1)
  have hG_grad : ∀ f, HasGradientAt G (gradG f) f :=
    fun f => ermObj_hasGradientAt lam hN hloss D f
  have hg_grad : ∀ f, HasGradientAt g (gradg f) f := by
    intro f
    exact hasGradientAt_const_mul_fn (1 / (n : ℝ))
      (hasGradientAt_sub_fn (hasGradientAt_loss_term hloss (D' k).1 (D' k).2 f)
        (hasGradientAt_loss_term hloss (D k).1 (D k).2 f))
  have hscG : stronglyConvex G lam := ermObj_stronglyConvex hlam hscN hconv D
  have hscGg : stronglyConvex (fun f => G f + g f) lam := by
    have heq : (fun f => G f + g f) = ermObj lam N loss D' := funext hGg_eq
    rw [heq]
    exact ermObj_stronglyConvex hlam hscN hconv D'
  have hf2' : ∀ f, G f2 + g f2 ≤ G f + g f := fun f => by rw [hGg_eq f2, hGg_eq f]; exact hf2 f
  have hbound_grad : ∀ f, ‖gradg f‖ ≤ 2 / (n : ℝ) := by
    intro f
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hterm_le : ∀ (z : EuclideanSpace ℝ (Fin d) × ℝ),
        ‖z.1‖ ≤ 1 → |z.2| ≤ 1 → ‖(z.2 * dloss (z.2 * inner ℝ f z.1)) • z.1‖ ≤ 1 := by
      intro z hx hy
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have h1 : |z.2| * |dloss (z.2 * inner ℝ f z.1)| ≤ 1 * 1 :=
        mul_le_mul hy (hlip _) (abs_nonneg _) (by norm_num)
      have h2 : (|z.2| * |dloss (z.2 * inner ℝ f z.1)|) * ‖z.1‖ ≤ 1 * 1 :=
        mul_le_mul (by linarith) hx (norm_nonneg _) (by norm_num)
      linarith
    have h1 := hterm_le (D' k) (hD' k).1 (hD' k).2
    have h2 := hterm_le (D k) (hD k).1 (hD k).2
    dsimp only [gradg]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn_pos)]
    have htri := norm_sub_le
      (((D' k).2 * dloss ((D' k).2 * inner ℝ f (D' k).1)) • (D' k).1)
      (((D k).2 * dloss ((D k).2 * inner ℝ f (D k).1)) • (D k).1)
    calc
      1 / (n : ℝ) *
          ‖((D' k).2 * dloss ((D' k).2 * inner ℝ f (D' k).1)) • (D' k).1 -
            ((D k).2 * dloss ((D k).2 * inner ℝ f (D k).1)) • (D k).1‖
          ≤ 1 / (n : ℝ) * 2 := mul_le_mul_of_nonneg_left (by linarith) (one_div_nonneg.mpr hn_pos.le)
      _ = 2 / (n : ℝ) := by ring
  have hbdd : BddAbove (Set.range (fun f => ‖gradg f‖)) :=
    ⟨2 / (n : ℝ), by rintro _ ⟨f, rfl⟩; exact hbound_grad f⟩
  have hlem := aux_prove_claim_1 d lam hlam G g gradG gradg hG_grad hg_grad hscG hscGg f1 f2 hf1 hf2' hbdd
  have hsup_le : sSup (Set.range (fun f => ‖gradg f‖)) ≤ 2 / (n : ℝ) :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨f, rfl⟩; exact hbound_grad f)
  calc
    ‖f1 - f2‖ ≤ (1 / lam) * sSup (Set.range (fun f => ‖gradg f‖)) := hlem
    _ ≤ (1 / lam) * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_left hsup_le (one_div_nonneg.mpr hlam.le)
    _ = 2 / ((n : ℝ) * lam) := by ring

theorem aux_prove_claim_2 : aux_claim_2 := by
  intro n d hn lam hlam N gradN loss dloss hN hscN hconv hloss hlip D D' hD hD' hadj
  refine ⟨?_, ?_, ?_⟩
  · exact stronglyConvex_existsUnique_min hlam
      (fun f => ermObj_hasGradientAt lam hN hloss D f)
      (ermObj_stronglyConvex hlam hscN hconv D)
  · exact stronglyConvex_existsUnique_min hlam
      (fun f => ermObj_hasGradientAt lam hN hloss D' f)
      (ermObj_stronglyConvex hlam hscN hconv D')
  · intro f1 f2 hf1 hf2
    exact ermObj_sensitivity_bound hn hlam hN hscN hconv hloss hlip hD hD' hadj hf1 hf2

lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    MeasureTheory.Integrable (fun x : ℝ => Real.exp (-c * |x|)) MeasureTheory.volume := by
  have hpos : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-c * x))
      (Set.Ioi 0) MeasureTheory.volume := integrableOn_exp_mul_Ioi (by linarith) 0
  have hneg : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (c * x))
      (Set.Iic 0) MeasureTheory.volume := integrableOn_exp_mul_Iic hc 0
  have hpos' : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-c * |x|))
      (Set.Ioi 0) MeasureTheory.volume :=
    hpos.congr_fun (fun x hx => by rw [abs_of_pos (Set.mem_Ioi.mp hx)]) measurableSet_Ioi
  have hneg' : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-c * |x|))
      (Set.Iic 0) MeasureTheory.volume :=
    hneg.congr_fun (fun x hx => by rw [abs_of_nonpos (Set.mem_Iic.mp hx)]; ring_nf) measurableSet_Iic
  have hint := hneg'.union hpos'
  rw [Set.Iic_union_Ioi] at hint
  exact MeasureTheory.integrableOn_univ.mp hint

lemma integrable_exp_neg_mul_norm (d : ℕ) {beta : ℝ} (hbeta : 0 < beta) :
    MeasureTheory.Integrable
      (fun b : EuclideanSpace ℝ (Fin d) => Real.exp (-beta * ‖b‖))
      MeasureTheory.volume := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hemb := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  by_cases hd : d = 0
  · subst hd
    have huniv_eq : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = Metric.closedBall 0 1 := by
      ext b; simp [Subsingleton.elim b 0]
    have huniv_ne_top : MeasureTheory.volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) ≠ ⊤ := by
      rw [huniv_eq]; exact MeasureTheory.measure_closedBall_lt_top.ne
    have h0 : MeasureTheory.Integrable (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : ℝ))
        MeasureTheory.volume :=
      MeasureTheory.integrableOn_univ.mp (MeasureTheory.integrableOn_const huniv_ne_top)
    exact h0.congr (Filter.Eventually.of_forall fun b => by simp [Subsingleton.elim b 0])
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hc_pos : 0 < beta / (d : ℝ) := div_pos hbeta hd_pos
    let dom : (Fin d → ℝ) → ℝ := fun x => ∏ j : Fin d, Real.exp (-(beta / (d : ℝ)) * |x j|)
    have hprod_int : MeasureTheory.Integrable dom MeasureTheory.volume :=
      MeasureTheory.Integrable.fintype_prod
        (f := fun _ : Fin d => fun t : ℝ => Real.exp (-(beta / (d : ℝ)) * |t|))
        (fun _ => integrable_exp_neg_mul_abs hc_pos)
    have hdom_int :
        MeasureTheory.Integrable
          (fun b : EuclideanSpace ℝ (Fin d) =>
            ∏ j : Fin d, Real.exp (-(beta / (d : ℝ)) * |b j|))
          MeasureTheory.volume :=
      ((hmp.integrable_comp_emb hemb (g := dom)).mpr hprod_int).congr
        (Filter.Eventually.of_forall fun b => by dsimp only [Function.comp_apply, dom]; congr 1)
    have hmeas :
        MeasureTheory.AEStronglyMeasurable
          (fun b : EuclideanSpace ℝ (Fin d) => Real.exp (-beta * ‖b‖))
          MeasureTheory.volume :=
      (by fun_prop : Continuous fun b : EuclideanSpace ℝ (Fin d) => Real.exp (-beta * ‖b‖)).aestronglyMeasurable
    refine hdom_int.mono' hmeas (Filter.Eventually.of_forall fun b => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsum_le : ∑ j : Fin d, |b j| ≤ (d : ℝ) * ‖b‖ := by
      calc
        ∑ j : Fin d, |b j| ≤ ∑ _j : Fin d, ‖b‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hsq : |b j| ^ 2 ≤ ‖b‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have h := Finset.single_le_sum (f := fun k : Fin d => ‖b k‖ ^ 2)
              (fun k _ => sq_nonneg _) (Finset.mem_univ j)
            simpa [Real.norm_eq_abs] using h
          nlinarith [abs_nonneg (b j), norm_nonneg b]
        _ = (d : ℝ) * ‖b‖ := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hmul : (beta / (d : ℝ)) * ∑ j : Fin d, |b j| ≤ (beta / (d : ℝ)) * ((d : ℝ) * ‖b‖) :=
      mul_le_mul_of_nonneg_left hsum_le hc_pos.le
    have hsimp : (beta / (d : ℝ)) * ((d : ℝ) * ‖b‖) = beta * ‖b‖ := by field_simp [hd_pos.ne']
    linarith

lemma outputPerturbAlpha_pos (d : ℕ) {beta : ℝ} (hbeta : 0 < beta) :
    0 < outputPerturbAlpha d beta := by
  have hint := integrable_exp_neg_mul_norm d hbeta
  have hball_pos :
      0 < (MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
    have hlt := MeasureTheory.measure_closedBall_lt_top
      (μ := MeasureTheory.volume) (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)
    have h0 := Metric.measure_ball_pos MeasureTheory.volume (0 : EuclideanSpace ℝ (Fin d)) one_pos
    exact ENNReal.toReal_pos (lt_of_lt_of_le h0 (MeasureTheory.measure_mono Metric.ball_subset_closedBall)).ne' hlt.ne
  have hconst_pos := mul_pos (Real.exp_pos (-beta)) hball_pos
  have hlow :
      ∫ _b in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, Real.exp (-beta) ≤
        ∫ b in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, Real.exp (-beta * ‖b‖) := by
    refine MeasureTheory.setIntegral_mono_on ?_ hint.integrableOn measurableSet_closedBall ?_
    · exact MeasureTheory.integrableOn_const MeasureTheory.measure_closedBall_lt_top.ne
    · intro b hb
      have hnb : ‖b‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
      apply Real.exp_le_exp.mpr; nlinarith
  have hsub := MeasureTheory.setIntegral_le_integral hint
    (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (Filter.Eventually.of_forall fun b => (Real.exp_pos (-beta * ‖b‖)).le)
  have hconst_eq :
      ∫ _b in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, Real.exp (-beta) =
        (MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
          Real.exp (-beta) := by simp [smul_eq_mul, MeasureTheory.measureReal_def]
  rw [hconst_eq] at hlow
  dsimp only [outputPerturbAlpha]
  linarith

lemma outputPerturbMeasure_univ (d : ℕ) {beta : ℝ} (hbeta : 0 < beta)
    (fStar : EuclideanSpace ℝ (Fin d)) :
    outputPerturbMeasure d beta fStar Set.univ = 1 := by
  have hint := integrable_exp_neg_mul_norm d hbeta
  have halpha_pos := outputPerturbAlpha_pos d hbeta
  have hdens_int :
      MeasureTheory.Integrable
        (fun f : EuclideanSpace ℝ (Fin d) => outputPerturbDensity d beta (f - fStar))
        MeasureTheory.volume :=
    (hint.const_mul (1 / outputPerturbAlpha d beta)).comp_sub_right fStar
  have hdens_nn : ∀ f, 0 ≤ outputPerturbDensity d beta (f - fStar) :=
    fun f => mul_nonneg (one_div_nonneg.mpr halpha_pos.le) (Real.exp_pos _).le
  have hint_eq :
      ∫ f : EuclideanSpace ℝ (Fin d), outputPerturbDensity d beta (f - fStar) = 1 := by
    rw [MeasureTheory.integral_sub_right_eq_self (outputPerturbDensity d beta) fStar
      (μ := MeasureTheory.volume)]
    dsimp only [outputPerturbDensity]
    rw [MeasureTheory.integral_const_mul]
    exact one_div_mul_cancel halpha_pos.ne'
  dsimp only [outputPerturbMeasure]
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hdens_int (Filter.Eventually.of_forall hdens_nn),
    hint_eq, ENNReal.ofReal_one]

lemma dpPairDef2_of_dpPairDef3 {α : Type*} [MeasurableSpace α] {eps : ℝ}
    {μ1 μ2 : MeasureTheory.Measure α} (h : dpPairDef3 eps μ1 μ2) :
    dpPairDef2 eps μ1 μ2 := by
  intro S hS
  have h1 := h S hS
  refine ⟨fun _ => ENNReal.div_le_of_le_mul h1.2, fun _ => ?_⟩
  have h2 : μ2 S ≤ ENNReal.ofReal (Real.exp eps) * μ1 S := by
    have hm := mul_le_mul_of_nonneg_left h1.1 (bot_le : (0 : ENNReal) ≤ ENNReal.ofReal (Real.exp eps))
    have hc : ENNReal.ofReal (Real.exp eps) * ENNReal.ofReal (Real.exp (-eps)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        ENNReal.ofReal_one]
    rw [← mul_assoc, hc, one_mul] at hm
    exact hm
  exact ENNReal.div_le_of_le_mul h2

lemma outputPerturbMeasure_dpPairDef3 {d : ℕ} {beta eps : ℝ}
    (hbeta : 0 < beta) {f1 f2 : EuclideanSpace ℝ (Fin d)}
    (hsens : beta * ‖f1 - f2‖ ≤ eps) :
    dpPairDef3 eps (outputPerturbMeasure d beta f1) (outputPerturbMeasure d beta f2) := by
  have halpha_pos := outputPerturbAlpha_pos d hbeta
  have hdens_pos : ∀ v : EuclideanSpace ℝ (Fin d), 0 < outputPerturbDensity d beta v :=
    fun v => mul_pos (one_div_pos.mpr halpha_pos) (Real.exp_pos _)
  have hratio_eq : ∀ f : EuclideanSpace ℝ (Fin d),
      outputPerturbDensity d beta (f - f1) / outputPerturbDensity d beta (f - f2) =
        Real.exp (-beta * ‖f - f1‖ - (-beta * ‖f - f2‖)) := fun f => by
    dsimp only [outputPerturbDensity]
    rw [mul_div_mul_left _ _ (one_div_pos.mpr halpha_pos).ne', Real.exp_sub]
  have hpw_upper : ∀ f : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (outputPerturbDensity d beta (f - f1)) ≤
        ENNReal.ofReal (Real.exp eps) * ENNReal.ofReal (outputPerturbDensity d beta (f - f2)) := by
    intro f
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rw [← div_le_iff₀ (hdens_pos (f - f2)), hratio_eq]
    apply Real.exp_le_exp.mpr
    have htri : ‖f - f2‖ - ‖f - f1‖ ≤ ‖f1 - f2‖ := by
      have h1 := norm_sub_norm_le (f - f2) (f - f1)
      have h2 : (f - f2) - (f - f1) = f1 - f2 := by abel
      rwa [h2] at h1
    have hmul := mul_le_mul_of_nonneg_left htri hbeta.le
    linarith
  have hpw_lower : ∀ f : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (Real.exp (-eps)) * ENNReal.ofReal (outputPerturbDensity d beta (f - f2)) ≤
        ENNReal.ofReal (outputPerturbDensity d beta (f - f1)) := by
    intro f
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rw [← le_div_iff₀ (hdens_pos (f - f2)), hratio_eq]
    apply Real.exp_le_exp.mpr
    have htri : ‖f - f1‖ - ‖f - f2‖ ≤ ‖f1 - f2‖ := by
      have h1 := norm_sub_norm_le (f - f1) (f - f2)
      have h2 : (f - f1) - (f - f2) = -(f1 - f2) := by abel
      rw [h2, norm_neg] at h1; exact h1
    have hmul := mul_le_mul_of_nonneg_left htri hbeta.le
    linarith
  intro S hS
  have hdens_meas :
      Measurable (fun f : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (outputPerturbDensity d beta (f - f2))) := by
    dsimp only [outputPerturbDensity]; fun_prop
  dsimp only [outputPerturbMeasure]
  rw [MeasureTheory.withDensity_apply _ hS, MeasureTheory.withDensity_apply _ hS,
    ← MeasureTheory.lintegral_const_mul _ hdens_meas,
    ← MeasureTheory.lintegral_const_mul _ hdens_meas]
  exact ⟨MeasureTheory.lintegral_mono hpw_lower, MeasureTheory.lintegral_mono hpw_upper⟩

-- === MODULE: M02_Base.lean ===
theorem aux_prove_claim_3 : aux_claim_3 := by
  intro n d hn lam eps hlam heps N gradN loss dloss hN hscN hconv hloss hlip
  dsimp only
  set beta : ℝ := (n : ℝ) * lam * eps / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbeta_pos : 0 < beta := by positivity
  have hint := integrable_exp_neg_mul_norm d hbeta_pos
  have halpha_pos := outputPerturbAlpha_pos d hbeta_pos
  refine ⟨hint, halpha_pos, ?_⟩
  intro D D' hD hD' hadj
  have hc2 := aux_prove_claim_2 n d hn lam hlam N gradN loss dloss hN hscN hconv hloss hlip
    D D' hD hD' hadj
  refine ⟨hc2.1, hc2.2.1, ?_⟩
  intro f1 f2 hf1 hf2
  have hsens : ‖f1 - f2‖ ≤ 2 / ((n : ℝ) * lam) := hc2.2.2 f1 f2 hf1 hf2
  have hbeta_sens : beta * ‖f1 - f2‖ ≤ eps := by
    calc beta * ‖f1 - f2‖ ≤ beta * (2 / ((n : ℝ) * lam)) := mul_le_mul_of_nonneg_left hsens hbeta_pos.le
      _ = eps := by dsimp only [beta]; field_simp [hn_pos.ne', hlam.ne']
  have hdp := outputPerturbMeasure_dpPairDef3 hbeta_pos hbeta_sens
  have hdens_pos : ∀ v : EuclideanSpace ℝ (Fin d), 0 < outputPerturbDensity d beta v :=
    fun v => mul_pos (one_div_pos.mpr halpha_pos) (Real.exp_pos _)
  have hratio_eq : ∀ f : EuclideanSpace ℝ (Fin d),
      outputPerturbDensity d beta (f - f1) / outputPerturbDensity d beta (f - f2) =
        Real.exp (-beta * ‖f - f1‖ - (-beta * ‖f - f2‖)) := fun f => by
    dsimp only [outputPerturbDensity]
    rw [mul_div_mul_left _ _ (one_div_pos.mpr halpha_pos).ne', Real.exp_sub]
  refine ⟨outputPerturbMeasure_univ d hbeta_pos f1, outputPerturbMeasure_univ d hbeta_pos f2,
    fun f => ⟨?_, ?_⟩, fun S hS => ⟨(hdp S hS).1, (hdp S hS).2, (dpPairDef2_of_dpPairDef3 hdp S hS).1⟩⟩
  · rw [hratio_eq]
    apply Real.exp_le_exp.mpr
    have htri : ‖f - f1‖ - ‖f - f2‖ ≤ ‖f1 - f2‖ := by
      have h1 := norm_sub_norm_le (f - f1) (f - f2)
      have h2 : (f - f1) - (f - f2) = -(f1 - f2) := by abel
      rw [h2, norm_neg] at h1; exact h1
    have hmul := mul_le_mul_of_nonneg_left htri hbeta_pos.le
    linarith
  · rw [hratio_eq]
    apply Real.exp_le_exp.mpr
    have htri : ‖f - f2‖ - ‖f - f1‖ ≤ ‖f1 - f2‖ := by
      have h1 := norm_sub_norm_le (f - f2) (f - f1)
      have h2 : (f - f2) - (f - f1) = f1 - f2 := by abel
      rwa [h2] at h1
    have hmul := mul_le_mul_of_nonneg_left htri hbeta_pos.le
    linarith

-- ============================================================================
-- Section D: Block 2 - Lemma 2 (lem:detlambda) and Theorem 2 (thm:objectivepriv)
-- ============================================================================

lemma charpoly_X_pow_dvd_of_finrank_range_le {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℂ)
    (hr : Module.finrank ℂ (LinearMap.range (Matrix.toLin' M)) ≤ 2) :
    Polynomial.X ^ (d - 2) ∣ M.charpoly := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' M)
  have hcard : Module.finrank ℂ (Fin d → ℂ) = d := Module.finrank_fin_fun ℂ
  have hker : d - 2 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' M)) := by omega
  -- Pick a basis of ker M and extend to a basis of (Fin d → ℂ)
  let K : Submodule ℂ (Fin d → ℂ) := LinearMap.ker (Matrix.toLin' M)
  let k : ℕ := Module.finrank ℂ K
  have hkd : k ≤ d := by
    have := Submodule.finrank_le K; omega
  obtain ⟨L, hKL⟩ := Submodule.exists_isCompl K
  let bK : Module.Basis (Fin k) ℂ K := Module.finBasisOfFinrankEq ℂ K rfl
  let l : ℕ := Module.finrank ℂ L
  have hkl : k + l = d := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq K L
    rw [hKL.sup_eq_top, hKL.inf_eq_bot, finrank_top, finrank_bot, add_zero, hcard] at hsum
    omega
  let bL : Module.Basis (Fin l) ℂ L := Module.finBasisOfFinrankEq ℂ L rfl
  let _eSum := bK
  let bAll : Module.Basis (Fin k ⊕ Fin l) ℂ (Fin d → ℂ) :=
    (Module.Basis.prod (Pi.basisFun ℂ (Fin k)) (Pi.basisFun ℂ (Fin l))).map
      (((bK.equivFun.symm.trans (LinearEquiv.refl ℂ K)).prodCongr
        (bL.equivFun.symm.trans (LinearEquiv.refl ℂ L))).trans
        (Submodule.prodEquivOfIsCompl K L hKL))
  let eIdx : Fin k ⊕ Fin l ≃ Fin d :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sum, hkl])
  let bFin : Module.Basis (Fin d) ℂ (Fin d → ℂ) := bAll.reindex eIdx
  let A' : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ :=
    LinearMap.toMatrix bAll bAll (Matrix.toLin' M)
  have hcp_eq : M.charpoly = A'.charpoly := by
    let eFin : Fin k ⊕ Fin l ≃ Fin d := Fintype.equivOfCardEq (by simp [Fintype.card_sum, hkl])
    let bFin : Module.Basis (Fin d) ℂ (Fin d → ℂ) := bAll.reindex eFin
    let P : Matrix (Fin d) (Fin d) ℂ := (Pi.basisFun ℂ (Fin d)).toMatrix bFin
    have hP_unit : IsUnit P.det := by
      have h := (Pi.basisFun ℂ (Fin d)).toMatrix_mul_toMatrix bFin (Pi.basisFun ℂ (Fin d))
      have hdet : P.det * (bFin.toMatrix (Pi.basisFun ℂ (Fin d))).det = 1 := by
        rw [← Matrix.det_mul, h, Module.Basis.toMatrix_self, Matrix.det_one]
      exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
    have hsim : LinearMap.toMatrix bFin bFin (Matrix.toLin' M) = P⁻¹ * M * P := by
      have hmul : P * LinearMap.toMatrix bFin bFin (Matrix.toLin' M) = M * P := by
        have hL := LinearMap.toMatrix_comp bFin bFin (Pi.basisFun ℂ (Fin d)) (LinearMap.id) (Matrix.toLin' M)
        have hR := LinearMap.toMatrix_comp bFin (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d)) (Matrix.toLin' M) (LinearMap.id)
        rw [LinearMap.id_comp] at hL; rw [LinearMap.comp_id] at hR
        have hMeq : LinearMap.toMatrix (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d)) (Matrix.toLin' M) = M := by
          ext i j; simp [LinearMap.toMatrix_apply, Pi.basisFun_apply]
        rw [hMeq] at hR
        have : P = LinearMap.toMatrix bFin (Pi.basisFun ℂ (Fin d)) LinearMap.id := by
          ext i j; simp [P, Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
        rw [this, ← hL, hR]
      calc LinearMap.toMatrix bFin bFin (Matrix.toLin' M)
          = P⁻¹ * (P * LinearMap.toMatrix bFin bFin (Matrix.toLin' M)) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP_unit, one_mul]
        _ = P⁻¹ * M * P := by rw [hmul, Matrix.mul_assoc]
    have hreidx : LinearMap.toMatrix bFin bFin (Matrix.toLin' M) = Matrix.reindex eFin eFin A' := by
      ext i j; simp [bFin, A', LinearMap.toMatrix_apply, Matrix.reindex_apply]
    calc M.charpoly = (M * (P * P⁻¹)).charpoly := by rw [Matrix.mul_nonsing_inv P hP_unit, mul_one]
      _ = ((M * P) * P⁻¹).charpoly := by rw [Matrix.mul_assoc]
      _ = (P⁻¹ * (M * P)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (P⁻¹ * M * P).charpoly := by rw [Matrix.mul_assoc]
      _ = (Matrix.reindex eFin eFin A').charpoly := by rw [← hsim, hreidx]
      _ = A'.charpoly := Matrix.charpoly_reindex eFin A'
  have hA'_zero : ∀ (r : Fin k ⊕ Fin l) (i : Fin k), A' r (Sum.inl i) = 0 := by
    intro r i
    have hvec : bAll (Sum.inl i) = (bK i : Fin d → ℂ) := by
      simp [bAll, Module.Basis.map_apply, Module.Basis.prod_apply, Pi.basisFun_apply]
    have hmem : (Matrix.toLin' M) (bAll (Sum.inl i)) = 0 := by
      rw [hvec]; exact (bK i).2
    simp [A', LinearMap.toMatrix_apply, hmem]
  let B : Matrix (Fin k) (Fin l) ℂ := fun i j => A' (Sum.inl i) (Sum.inr j)
  let D : Matrix (Fin l) (Fin l) ℂ := fun i j => A' (Sum.inr i) (Sum.inr j)
  have hA'_blk : A' = Matrix.fromBlocks 0 B 0 D := by
    ext r c
    cases r with
    | inl i =>
      cases c with
      | inl j => exact hA'_zero (Sum.inl i) j
      | inr j => rfl
    | inr i =>
      cases c with
      | inl j => exact hA'_zero (Sum.inr i) j
      | inr j => rfl
  rw [hcp_eq, hA'_blk]
  have hchar_blk : (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℂ) B 0 D).charpoly =
      Polynomial.X ^ k * D.charpoly := by
    have heq : (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℂ) B 0 D).charmatrix =
      Matrix.fromBlocks (Matrix.scalar (Fin k) Polynomial.X)
        (-(B.map Polynomial.C)) 0
        (Matrix.scalar (Fin l) Polynomial.X - D.map Polynomial.C) := by
      ext r c
      cases r <;> cases c <;> simp [Matrix.charmatrix, Matrix.fromBlocks, Matrix.scalar_apply,
        Matrix.diagonal_apply]
    change ((Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℂ) B 0 D).charmatrix).det = _
    rw [heq, Matrix.det_fromBlocks_zero₂₁]
    have hdet0 : (Matrix.scalar (Fin k) (Polynomial.X : Polynomial ℂ)).det = Polynomial.X ^ k := by
      rw [Matrix.scalar_apply, Matrix.det_diagonal]; simp
    rw [hdet0]; rfl
  rw [hchar_blk]
  exact dvd_mul_of_dvd_left (pow_dvd_pow Polynomial.X (by omega : d - 2 ≤ k)) _

theorem aux_prove_claim_5 : aux_claim_5 := by
  intro d A E hA hr
  let M : Matrix (Fin d) (Fin d) ℂ := A⁻¹ * E
  have hdetA_ne : A.det ≠ 0 := hA.ne_zero
  have hinvA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hdet_eq : ((A + E).det - A.det) / A.det = (1 + M).det - 1 := by
    have h1 : A + E = A * (1 + M) := by
      simp only [M, mul_add, mul_one, ← mul_assoc, hinvA, one_mul]
    rw [h1, Matrix.det_mul]
    field_simp [hdetA_ne]
  have hcp_det : (1 + M).det = (-1 : ℂ) ^ d * M.charpoly.eval (-1) := by
    have hev : M.charpoly.eval (-1) =
        ((Polynomial.evalRingHom (-1 : ℂ)).mapMatrix (Matrix.charmatrix M)).det := by
      rw [Matrix.charpoly]
      exact RingHom.map_det (Polynomial.evalRingHom (-1 : ℂ)) (Matrix.charmatrix M)
    have heq : (Polynomial.evalRingHom (-1 : ℂ)).mapMatrix (Matrix.charmatrix M) = -(1 + M) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix]; ring
      · simp [Matrix.charmatrix, hij]
    rw [hev, heq, Matrix.det_neg, Fintype.card_fin]
    have hsign : (-1 : ℂ) ^ d * (-1 : ℂ) ^ d = 1 := by
      rw [← mul_pow]; norm_num
    rw [← mul_assoc, hsign, one_mul]
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨0, 0, by simp, ?_⟩
    rw [hdet_eq, hcp_det, Matrix.charpoly, Matrix.det_isEmpty]
    simp
  · by_cases hd1 : d = 1
    · subst hd1
      let l1 : ℂ := M 0 0
      have hcp1 : M.charpoly = Polynomial.X - Polynomial.C l1 := by
        rw [Matrix.charpoly, Matrix.det_fin_one]
        simp [Matrix.charmatrix, l1]
      refine ⟨l1, 0, ?_, ?_⟩
      · exact ⟨hcp1, rfl⟩
      rw [hdet_eq, hcp_det, hcp1]
      simp
    · have hd2 : 2 ≤ d := by omega
      have hlin_r : Module.finrank ℂ (LinearMap.range (Matrix.toLin' M)) ≤ 2 := by
        have heq : Matrix.toLin' M = (Matrix.toLin' A⁻¹).comp (Matrix.toLin' E) :=
          Matrix.toLin'_mul A⁻¹ E
        rw [heq, LinearMap.range_comp]
        exact (Submodule.finrank_map_le _ _).trans hr
      obtain ⟨Q, hQ⟩ := charpoly_X_pow_dvd_of_finrank_range_le M hlin_r
      have hmonic_cp : M.charpoly.Monic := Matrix.charpoly_monic M
      have hdeg_cp : M.charpoly.natDegree = d := by
        simpa [Fintype.card_fin] using Matrix.charpoly_natDegree_eq_dim M
      have hQ_ne : Q ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hQ; exact hmonic_cp.ne_zero hQ
      have hdeg_Q : Q.natDegree = 2 := by
        have h1 := Polynomial.natDegree_mul (pow_ne_zero (d - 2) Polynomial.X_ne_zero) hQ_ne
        rw [← hQ, hdeg_cp, Polynomial.natDegree_X_pow] at h1
        omega
      have hmonic_Q : Q.Monic := by
        have h1 := congrArg Polynomial.leadingCoeff hQ
        rw [hmonic_cp.leadingCoeff, Polynomial.leadingCoeff_mul,
          (Polynomial.monic_X_pow (d - 2)).leadingCoeff, one_mul] at h1
        exact h1.symm
      have hsplit : Q.Splits := IsAlgClosed.splits Q
      have hprod := hsplit.eq_prod_roots
      rw [hmonic_Q.leadingCoeff, Polynomial.C_1, one_mul] at hprod
      have hcard_roots : Q.roots.card = 2 := by
        rw [← hdeg_Q]; exact hsplit.natDegree_eq_card_roots.symm
      obtain ⟨l1, l2, hroots⟩ := Multiset.card_eq_two.mp hcard_roots
      have hQ_eq : Q = (Polynomial.X - Polynomial.C l1) * (Polynomial.X - Polynomial.C l2) := by
        rw [hprod, hroots]; simp
      have hcp_eq : M.charpoly =
          Polynomial.X ^ (d - 2) * (Polynomial.X - Polynomial.C l1) *
            (Polynomial.X - Polynomial.C l2) := by
        rw [hQ, hQ_eq, mul_assoc]
      refine ⟨l1, l2, ?_, ?_⟩
      · rw [if_neg hd0, if_neg hd1, hcp_eq]
      rw [hdet_eq, hcp_det, hcp_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      have hsign : (-1 : ℂ) ^ d * (-1 : ℂ) ^ (d - 2) = 1 := by
        rw [← pow_add]
        have heven : Even (d + (d - 2)) := ⟨d - 1, by omega⟩
        exact heven.neg_one_pow
      calc (-1 : ℂ) ^ d * ((-1) ^ (d - 2) * (-1 - l1) * (-1 - l2)) - 1
          = ((-1 : ℂ) ^ d * (-1 : ℂ) ^ (d - 2)) * ((-1 - l1) * (-1 - l2)) - 1 := by ring
        _ = 1 * ((-1 - l1) * (-1 - l2)) - 1 := by rw [hsign]
        _ = l1 + l2 + l1 * l2 := by ring

-- Helper lemmas for Objective Perturbation (Theorem 2, Corollaries 2, 3, 4)

lemma objPerturb_params_pos {n : ℕ} (hn : 0 < n) {lam eps c : ℝ}
    (hlam : 0 < lam) (heps : 0 < eps) (hc : 0 ≤ c) :
    0 < objPerturbBeta n lam eps c ∧
    0 ≤ objPerturbDelta n lam eps c ∧
    0 < lam + objPerturbDelta n lam eps c ∧
    (1 + c / ((n : ℝ) * (lam + objPerturbDelta n lam eps c))) ^ 2 ≤
      Real.exp (eps - 2 * objPerturbBeta n lam eps c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : 1 + 2 * c / ((n : ℝ) * lam) + c ^ 2 / ((n : ℝ) ^ 2 * lam ^ 2) =
      (1 + c / ((n : ℝ) * lam)) ^ 2 := by field_simp [hn_pos.ne', hlam.ne']; ring
  have hbase_pos : 0 < 1 + c / ((n : ℝ) * lam) := by positivity
  by_cases hpos : 0 < objPerturbEpsPrime n lam eps c
  · have hbeta : objPerturbBeta n lam eps c = objPerturbEpsPrime n lam eps c / 2 := by
      simp [objPerturbBeta, hpos]
    have hdelta : objPerturbDelta n lam eps c = 0 := by simp [objPerturbDelta, hpos]
    refine ⟨by linarith, by rw [hdelta], by linarith, ?_⟩
    rw [hdelta, hbeta, add_zero]
    have hexp_eq : eps - 2 * (objPerturbEpsPrime n lam eps c / 2) =
        Real.log ((1 + c / ((n : ℝ) * lam)) ^ 2) := by
      dsimp only [objPerturbEpsPrime]; rw [hsq]; ring
    rw [hexp_eq, Real.exp_log (pow_pos hbase_pos 2)]
  · have hbeta : objPerturbBeta n lam eps c = eps / 4 := by
      simp [objPerturbBeta, hpos]; ring
    have hdelta : objPerturbDelta n lam eps c =
        c / ((n : ℝ) * (Real.exp (eps / 4) - 1)) - lam := by
      simp [objPerturbDelta, hpos]
    have hexp_gt : 1 < Real.exp (eps / 4) := Real.one_lt_exp_iff.mpr (by linarith)
    have hden_pos : 0 < Real.exp (eps / 4) - 1 := by linarith
    have hlog_ge : eps ≤ Real.log ((1 + c / ((n : ℝ) * lam)) ^ 2) := by
      dsimp only [objPerturbEpsPrime] at hpos; rw [hsq] at hpos; linarith
    have hsq_ge : Real.exp eps ≤ (1 + c / ((n : ℝ) * lam)) ^ 2 := by
      have := Real.exp_le_exp.mpr hlog_ge
      rwa [Real.exp_log (pow_pos hbase_pos 2)] at this
    have hlin_gt : Real.exp (eps / 4) < 1 + c / ((n : ℝ) * lam) := by
      have h1 : Real.exp (eps / 4) < Real.exp (eps / 2) := Real.exp_lt_exp.mpr (by linarith)
      have h2 : (Real.exp (eps / 2)) ^ 2 = Real.exp eps := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h3 : Real.exp (eps / 2) ≤ 1 + c / ((n : ℝ) * lam) := by
        nlinarith [Real.exp_pos (eps / 2)]
      linarith
    have hc_pos : 0 < c := by
      by_contra hle; push_neg at hle
      have hc0 : c = 0 := le_antisymm hle hc
      rw [hc0, zero_div, add_zero] at hlin_gt
      linarith
    have hdelta_pos : 0 < objPerturbDelta n lam eps c := by
      rw [hdelta]
      have h1 : Real.exp (eps / 4) - 1 < c / ((n : ℝ) * lam) := by linarith
      have h2 : (Real.exp (eps / 4) - 1) * ((n : ℝ) * lam) < c :=
        (lt_div_iff₀ (mul_pos hn_pos hlam)).mp h1
      have h3 : lam < c / ((n : ℝ) * (Real.exp (eps / 4) - 1)) := by
        rw [lt_div_iff₀ (mul_pos hn_pos hden_pos)]; linarith
      linarith
    refine ⟨by linarith, hdelta_pos.le, by linarith, ?_⟩
    rw [hdelta, hbeta]
    have hsum : lam + (c / ((n : ℝ) * (Real.exp (eps / 4) - 1)) - lam) =
        c / ((n : ℝ) * (Real.exp (eps / 4) - 1)) := by ring
    rw [hsum]
    have hfrac : c / ((n : ℝ) * (c / ((n : ℝ) * (Real.exp (eps / 4) - 1)))) =
        Real.exp (eps / 4) - 1 := by
      field_simp [hn_pos.ne', hc_pos.ne', hden_pos.ne']
    rw [hfrac, add_sub_cancel, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr; linarith

lemma objPerturb_hasGradientAt {n d : ℕ} (hn : 0 < n) (lam delta : ℝ)
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {loss dloss : ℝ → ℝ}
    (hN : ∀ f, HasGradientAt N (gradN f) f)
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (b f : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (objPerturbObj lam delta N loss D b)
      ((1 / (n : ℝ)) • (b - objPerturbMap lam delta gradN dloss D f)) f := by
  have h1 := ermObj_hasGradientAt lam hN hloss D f
  have h2 : HasGradientAt (fun w : EuclideanSpace ℝ (Fin d) => (1 / (n : ℝ)) * inner ℝ b w)
      ((1 / (n : ℝ)) • b) f := by
    have hi : HasGradientAt (fun w : EuclideanSpace ℝ (Fin d) => inner ℝ b w) b f := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) b).hasFDerivAt
    exact hasGradientAt_const_mul_fn (1 / (n : ℝ)) hi
  have h3 : HasGradientAt (fun w : EuclideanSpace ℝ (Fin d) => (delta / 2) * ‖w‖ ^ 2)
      (delta • f) f := by
    have h := hasGradientAt_const_mul_fn delta (hasGradientAt_l2Reg f)
    have hfn : (fun w : EuclideanSpace ℝ (Fin d) => delta * l2Reg w) =
        (fun w => (delta / 2) * ‖w‖ ^ 2) := by ext w; dsimp only [l2Reg]; ring
    rwa [hfn] at h
  have hsum := hasGradientAt_add_fn (hasGradientAt_add_fn h1 h2) h3
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hgeq : (1 / (n : ℝ)) • (b - objPerturbMap lam delta gradN dloss D f) =
      ((1 / (n : ℝ)) • ∑ i : Fin n, ((D i).2 * dloss ((D i).2 * inner ℝ f (D i).1)) • (D i).1 +
        lam • gradN f) + (1 / (n : ℝ)) • b + delta • f := by
    dsimp only [objPerturbMap]
    ext j
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hn_ne]; ring
  rw [hgeq]; exact hsum

lemma objPerturb_bijection {n d : ℕ} (hn : 0 < n) {lam delta : ℝ}
    (hlam : 0 < lam) (hdelta : 0 ≤ delta)
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {loss dloss : ℝ → ℝ}
    (hN : ∀ f, HasGradientAt N (gradN f) f)
    (hscN : stronglyConvex N 1)
    (hconv : ConvexOn ℝ Set.univ loss)
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    ∀ b : EuclideanSpace ℝ (Fin d),
      ∃! f, objPerturbMap lam delta gradN dloss D f = b ∧
        ∀ w, objPerturbObj lam delta N loss D b f ≤ objPerturbObj lam delta N loss D b w := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  intro b
  have hsc : stronglyConvex (objPerturbObj lam delta N loss D b) (lam + delta) := by
    have h1 := ermObj_stronglyConvex hlam hscN hconv D
    have h2 := stronglyConvex_linear b
    have h3 : stronglyConvex (fun f => (1 / (n : ℝ)) * inner ℝ b f) 0 := by
      simpa using stronglyConvex_const_mul (one_div_nonneg.mpr hn_pos.le) h2
    have h4 : stronglyConvex (fun f : EuclideanSpace ℝ (Fin d) => (delta / 2) * ‖f‖ ^ 2) delta := by
      have hsc_m := stronglyConvex_const_mul hdelta (stronglyConvex_l2Reg (d := d))
      have hfn : (fun f : EuclideanSpace ℝ (Fin d) => delta * l2Reg f) =
          (fun f => (delta / 2) * ‖f‖ ^ 2) := by ext f; dsimp only [l2Reg]; ring
      simpa only [hfn, mul_one] using hsc_m
    have h12 := stronglyConvex_add_fn h1 h3
    rw [add_zero] at h12
    exact stronglyConvex_add_fn h12 h4
  have hgrad := fun f => objPerturb_hasGradientAt hn lam delta hN hloss D b f
  obtain ⟨fStar, hfMin, hfUniq⟩ := stronglyConvex_existsUnique_min (by linarith) hgrad hsc
  have hmap_eq : objPerturbMap lam delta gradN dloss D fStar = b := by
    have hg0 := grad_eq_zero_of_isMin (hgrad fStar) hfMin
    have hsub0 : b - objPerturbMap lam delta gradN dloss D fStar = 0 :=
      (smul_eq_zero.mp hg0).resolve_left (one_div_pos.mpr hn_pos).ne'
    exact (sub_eq_zero.mp hsub0).symm
  exact ⟨fStar, ⟨hmap_eq, hfMin⟩, fun y hy => hfUniq y hy.2⟩

lemma objPerturbMap_leftInverse_sol {n d : ℕ} (hn : 0 < n) {lam delta : ℝ}
    (hlam : 0 < lam) (hdelta : 0 ≤ delta)
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {loss dloss : ℝ → ℝ}
    (hN : ∀ f, HasGradientAt N (gradN f) f)
    (hscN : stronglyConvex N 1)
    (hconv : ConvexOn ℝ Set.univ loss)
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    Function.LeftInverse (objPerturbSol lam delta N loss D)
      (objPerturbMap lam delta gradN dloss D) ∧
    Function.RightInverse (objPerturbSol lam delta N loss D)
      (objPerturbMap lam delta gradN dloss D) := by
  have hbij := objPerturb_bijection hn hlam hdelta hN hscN hconv hloss D
  have huniq_min : ∀ b, ∃! f, ∀ w,
      objPerturbObj lam delta N loss D b f ≤ objPerturbObj lam delta N loss D b w := by
    intro b
    obtain ⟨f, ⟨_, hmin⟩, huniq⟩ := hbij b
    refine ⟨f, hmin, fun y hy => ?_⟩
    have hg0 := grad_eq_zero_of_isMin (objPerturb_hasGradientAt hn lam delta hN hloss D b y) hy
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsub0 : b - objPerturbMap lam delta gradN dloss D y = 0 :=
      (smul_eq_zero.mp hg0).resolve_left (one_div_pos.mpr hn_pos).ne'
    exact huniq y ⟨(sub_eq_zero.mp hsub0).symm, hy⟩
  have hsol_spec : ∀ b, objPerturbMap lam delta gradN dloss D (objPerturbSol lam delta N loss D b) = b := by
    intro b
    have hspec : ∀ w, objPerturbObj lam delta N loss D b (objPerturbSol lam delta N loss D b) ≤
        objPerturbObj lam delta N loss D b w := by
      dsimp only [objPerturbSol]
      rw [dif_pos (huniq_min b)]
      exact (Classical.choose_spec (huniq_min b)).1
    have hg0 := grad_eq_zero_of_isMin
      (objPerturb_hasGradientAt hn lam delta hN hloss D b (objPerturbSol lam delta N loss D b)) hspec
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsub0 : b - objPerturbMap lam delta gradN dloss D (objPerturbSol lam delta N loss D b) = 0 :=
      (smul_eq_zero.mp hg0).resolve_left (one_div_pos.mpr hn_pos).ne'
    exact (sub_eq_zero.mp hsub0).symm
  refine ⟨?_, hsol_spec⟩
  intro f
  set b := objPerturbMap lam delta gradN dloss D f
  obtain ⟨f0, ⟨h0_eq, h0_min⟩, h0_uniq⟩ := hbij b
  have hsc : stronglyConvex (objPerturbObj lam delta N loss D b) (lam + delta) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h1 := ermObj_stronglyConvex hlam hscN hconv D
    have h2 : stronglyConvex (fun w => (1 / (n : ℝ)) * inner ℝ b w) 0 := by
      simpa using stronglyConvex_const_mul (one_div_nonneg.mpr hn_pos.le) (stronglyConvex_linear b)
    have h3 : stronglyConvex (fun w : EuclideanSpace ℝ (Fin d) => (delta / 2) * ‖w‖ ^ 2) delta := by
      have hsc_m := stronglyConvex_const_mul hdelta (stronglyConvex_l2Reg (d := d))
      have hfn : (fun w : EuclideanSpace ℝ (Fin d) => delta * l2Reg w) =
          (fun w => (delta / 2) * ‖w‖ ^ 2) := by ext w; dsimp only [l2Reg]; ring
      simpa only [hfn, mul_one] using hsc_m
    have h12 := stronglyConvex_add_fn h1 h2
    rw [add_zero] at h12
    exact stronglyConvex_add_fn h12 h3
  have hf_min : ∀ w, objPerturbObj lam delta N loss D b f ≤ objPerturbObj lam delta N loss D b w := by
    intro w
    have hfo := stronglyConvex_firstOrder (fun x => objPerturb_hasGradientAt hn lam delta hN hloss D b x) hsc f w
    have hgf : (1 / (n : ℝ)) • (b - objPerturbMap lam delta gradN dloss D f) = 0 := by
      simp [b]
    rw [hgf, inner_zero_left, add_zero] at hfo
    have hnn : 0 ≤ ((lam + delta) / 2) * ‖w - f‖ ^ 2 := by positivity
    linarith
  have hf_eq : f = f0 := h0_uniq f ⟨rfl, hf_min⟩
  have hsol_eq : objPerturbSol lam delta N loss D b = f0 := by
    dsimp only [objPerturbSol]
    rw [dif_pos (huniq_min b)]
    exact (huniq_min b).unique (Classical.choose_spec (huniq_min b)).1 h0_min
  rw [hsol_eq, hf_eq]

lemma objPerturbMap_stronglyMonotone {n d : ℕ} (hn : 0 < n) {lam delta : ℝ}
    (hlam : 0 < lam) (hdelta : 0 ≤ delta)
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {loss dloss : ℝ → ℝ}
    (hN : ∀ f, HasGradientAt N (gradN f) f)
    (hscN : stronglyConvex N 1)
    (hconv : ConvexOn ℝ Set.univ loss)
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (f1 f2 : EuclideanSpace ℝ (Fin d)) :
    (n : ℝ) * (lam + delta) * ‖f1 - f2‖ ≤
      ‖objPerturbMap lam delta gradN dloss D f1 - objPerturbMap lam delta gradN dloss D f2‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsc : stronglyConvex (objPerturbObj lam delta N loss D 0) (lam + delta) := by
    have h1 := ermObj_stronglyConvex hlam hscN hconv D
    have h2 : stronglyConvex (fun w => (1 / (n : ℝ)) * inner ℝ (0 : EuclideanSpace ℝ (Fin d)) w) 0 := by
      simpa using stronglyConvex_const_mul (one_div_nonneg.mpr hn_pos.le) (stronglyConvex_linear 0)
    have h3 : stronglyConvex (fun w : EuclideanSpace ℝ (Fin d) => (delta / 2) * ‖w‖ ^ 2) delta := by
      have hsc_m := stronglyConvex_const_mul hdelta (stronglyConvex_l2Reg (d := d))
      have hfn : (fun w : EuclideanSpace ℝ (Fin d) => delta * l2Reg w) =
          (fun w => (delta / 2) * ‖w‖ ^ 2) := by ext w; dsimp only [l2Reg]; ring
      simpa only [hfn, mul_one] using hsc_m
    have h12 := stronglyConvex_add_fn h1 h2
    rw [add_zero] at h12
    exact stronglyConvex_add_fn h12 h3
  have hmono := stronglyConvex_monotone
    (fun f => objPerturb_hasGradientAt hn lam delta hN hloss D 0 f) hsc f1 f2
  have hgrad_diff :
      (1 / (n : ℝ)) • (0 - objPerturbMap lam delta gradN dloss D f1) -
        (1 / (n : ℝ)) • (0 - objPerturbMap lam delta gradN dloss D f2) =
      (1 / (n : ℝ)) • (objPerturbMap lam delta gradN dloss D f2 -
        objPerturbMap lam delta gradN dloss D f1) := by
    simp only [zero_sub, smul_neg, sub_neg_eq_add, smul_sub]
    abel
  rw [hgrad_diff, inner_smul_left] at hmono
  simp only [conj_trivial] at hmono
  have hcs := real_inner_le_norm
    (objPerturbMap lam delta gradN dloss D f2 - objPerturbMap lam delta gradN dloss D f1)
    (f1 - f2)
  rw [norm_sub_rev] at hcs
  have hmul : (lam + delta) * ‖f1 - f2‖ ^ 2 ≤
      (1 / (n : ℝ)) * (‖objPerturbMap lam delta gradN dloss D f1 -
        objPerturbMap lam delta gradN dloss D f2‖ * ‖f1 - f2‖) :=
    hmono.trans (mul_le_mul_of_nonneg_left hcs (one_div_nonneg.mpr hn_pos.le))
  by_cases h0 : ‖f1 - f2‖ = 0
  · rw [h0, mul_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖f1 - f2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hstep : (lam + delta) * ‖f1 - f2‖ ≤
        (1 / (n : ℝ)) * ‖objPerturbMap lam delta gradN dloss D f1 -
          objPerturbMap lam delta gradN dloss D f2‖ := by
      have : ((lam + delta) * ‖f1 - f2‖) * ‖f1 - f2‖ ≤
          ((1 / (n : ℝ)) * ‖objPerturbMap lam delta gradN dloss D f1 -
            objPerturbMap lam delta gradN dloss D f2‖) * ‖f1 - f2‖ := by
        simpa [sq, mul_assoc] using hmul
      exact le_of_mul_le_mul_right this hpos
    have hmuln := mul_le_mul_of_nonneg_left hstep hn_pos.le
    calc (n : ℝ) * (lam + delta) * ‖f1 - f2‖
        = (n : ℝ) * ((lam + delta) * ‖f1 - f2‖) := by ring
      _ ≤ (n : ℝ) * ((1 / (n : ℝ)) * ‖objPerturbMap lam delta gradN dloss D f1 -
            objPerturbMap lam delta gradN dloss D f2‖) := hmuln
      _ = ‖objPerturbMap lam delta gradN dloss D f1 -
            objPerturbMap lam delta gradN dloss D f2‖ := by field_simp [hn_pos.ne']

lemma objPerturbSol_continuous {n d : ℕ} (hn : 0 < n) {lam delta : ℝ}
    (hlam : 0 < lam) (hdelta : 0 ≤ delta)
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {loss dloss : ℝ → ℝ}
    (hN : ∀ f, HasGradientAt N (gradN f) f)
    (hscN : stronglyConvex N 1)
    (hconv : ConvexOn ℝ Set.univ loss)
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    Continuous (objPerturbSol lam delta N loss D) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinv := (objPerturbMap_leftInverse_sol hn hlam hdelta hN hscN hconv hloss D).2
  have hlip : LipschitzWith (((n : ℝ) * (lam + delta))⁻¹).toNNReal
      (objPerturbSol lam delta N loss D) := by
    intro b1 b2
    have hmono := objPerturbMap_stronglyMonotone hn hlam hdelta hN hscN hconv hloss D
      (objPerturbSol lam delta N loss D b1) (objPerturbSol lam delta N loss D b2)
    rw [hinv b1, hinv b2] at hmono
    have hpos : 0 < (n : ℝ) * (lam + delta) := by positivity
    have hle : ‖objPerturbSol lam delta N loss D b1 - objPerturbSol lam delta N loss D b2‖ ≤
        ((n : ℝ) * (lam + delta))⁻¹ * ‖b1 - b2‖ := by
      have := (le_div_iff₀' hpos).mpr hmono
      rwa [div_eq_inv_mul] at this
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (inv_nonneg.mpr hpos.le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
    exact ENNReal.ofReal_le_ofReal hle
  exact hlip.continuous

-- Rank-1 matrix determinant lemma ratio bound for symmetric PD matrices:
-- If A0 is symm PD with <A0 v, v> >= m * ||v||^2 (m > 0),
-- and A = A0 + w1 * (u u^T), A' = A0 + w2 * (v v^T) with 0 <= w1, w2 <= c, ||u||, ||v|| <= 1,
-- then det(A) > 0, det(A') > 0, and det(A') / det(A) <= 1 + c / m.
lemma symmPD_rank1_det_ratio {d : ℕ} {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c)
    (A0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hsym : ∀ x y, inner ℝ (A0 x) y = inner ℝ x (A0 y))
    (hpd : ∀ x, m * ‖x‖ ^ 2 ≤ inner ℝ (A0 x) x)
    (u v : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (w1 w2 : ℝ) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw2c : w2 ≤ c) :
    let rank1 (w : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.smulRight (w • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) z) z
    0 < (A0 + rank1 w1 u).det ∧
    0 < (A0 + rank1 w2 v).det ∧
    (A0 + rank1 w2 v).det / (A0 + rank1 w1 u).det ≤ 1 + c / m := by
  intro rank1
  let e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ))
  let M0 : Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toMatrix' (e.toLinearMap.comp (A0.toLinearMap.comp e.symm.toLinearMap))
  have hM0_apply : ∀ x y : Fin d → ℝ,
      dotProduct x (M0.mulVec y) = inner ℝ (e.symm x) (A0 (e.symm y)) := by
    intro x y
    have : M0.mulVec y = e (A0 (e.symm y)) := by
      simp [M0, Matrix.toLin'_apply]
    rw [this]
    simp [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hM0_herm : M0.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    have h1 := hM0_apply (Pi.single i 1) (Pi.single j 1)
    have h2 := hM0_apply (Pi.single j 1) (Pi.single i 1)
    simp only [Matrix.mulVec_single, single_dotProduct, one_mul, mul_one] at h1 h2
    have heq : inner ℝ (e.symm (Pi.single i 1)) (A0 (e.symm (Pi.single j 1))) =
        inner ℝ (e.symm (Pi.single j 1)) (A0 (e.symm (Pi.single i 1))) := by
      rw [← hsym, real_inner_comm]
    have h1' : M0 i j = inner ℝ (e.symm (Pi.single i 1)) (A0 (e.symm (Pi.single j 1))) := by
      simpa [dotProduct, Pi.single_apply, Matrix.mulVec] using h1
    have h2' : M0 j i = inner ℝ (e.symm (Pi.single j 1)) (A0 (e.symm (Pi.single i 1))) := by
      simpa [dotProduct, Pi.single_apply, Matrix.mulVec] using h2
    rw [h1', h2', heq]
  have hM0_pd : M0.PosDef := by
    refine ⟨hM0_herm, fun x hx => ?_⟩
    have hsum_eq : (x.sum fun i xi => x.sum fun j xj => xi * M0 i j * xj) =
        dotProduct (x : Fin d → ℝ) (M0.mulVec (x : Fin d → ℝ)) := by
      rw [Finsupp.sum_fintype x _ (fun _ => by simp)]
      have hinner : ∀ i : Fin d, (x.sum fun j xj => x i * M0 i j * xj) =
          ∑ j : Fin d, x i * M0 i j * x j := fun i =>
        Finsupp.sum_fintype x _ (fun _ => by simp)
      simp_rw [hinner]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    change 0 < x.sum fun i xi => x.sum fun j xj => xi * M0 i j * xj
    rw [hsum_eq, hM0_apply (x : Fin d → ℝ) (x : Fin d → ℝ)]
    have hx_fun : (x : Fin d → ℝ) ≠ 0 := fun h0 => hx (Finsupp.ext fun i => congrFun h0 i)
    have hx' : e.symm (x : Fin d → ℝ) ≠ 0 := fun h0 => hx_fun (e.symm.injective (by simpa using h0))
    have hpos : 0 < ‖e.symm (x : Fin d → ℝ)‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx') 2
    rw [real_inner_comm]
    exact lt_of_lt_of_le (mul_pos hm hpos) (hpd (e.symm (x : Fin d → ℝ)))
  have hM0_det_pos : 0 < M0.det := hM0_pd.det_pos
  have hM0_unit : IsUnit M0.det := hM0_det_pos.ne'.isUnit
  have hrank1_det : ∀ (w : ℝ) (z : EuclideanSpace ℝ (Fin d)),
      (A0 + rank1 w z).det = M0.det * (1 + w * dotProduct (e z) (M0⁻¹.mulVec (e z))) := by
    intro w z
    let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      e.toLinearMap.comp ((A0 + rank1 w z).toLinearMap.comp e.symm.toLinearMap)
    have hdet_eq : (A0 + rank1 w z).det = (LinearMap.toMatrix' L).det := by
      have h1 : (A0 + rank1 w z).det = LinearMap.det (A0 + rank1 w z).toLinearMap := rfl
      have h2 : LinearMap.det L = LinearMap.det (A0 + rank1 w z).toLinearMap :=
        LinearMap.det_conj (A0 + rank1 w z).toLinearMap e
      rw [h1, ← h2, ← LinearMap.det_toMatrix']
    let p : Matrix (Fin d) (Fin 1) ℝ := fun i _ => w * e z i
    let q : Matrix (Fin 1) (Fin d) ℝ := fun _ j => e z j
    have hmat : LinearMap.toMatrix' L = M0 + p * q := by
      ext i j
      have hLij : (LinearMap.toMatrix' L) i j = (L (Pi.single j 1)) i := by
        simp [LinearMap.toMatrix'_apply]
      have hMij : M0 i j = (e (A0 (e.symm (Pi.single j 1)))) i := by
        simp [M0, LinearMap.toMatrix'_apply]
      change (LinearMap.toMatrix' L) i j = M0 i j + (p * q) i j
      rw [hLij, hMij]
      have hrank : ((rank1 w z) (e.symm (Pi.single j 1))) i = (p * q) i j := by
        have hdot : inner ℝ z (e.symm (Pi.single j 1)) = e z j := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          change (Pi.single j (1 : ℝ)) ⬝ᵥ star z.ofLp = e z j
          rw [single_dotProduct]
          simp [e]
        change w * inner ℝ z (e.symm (Pi.single j 1)) * e z i = (p * q) i j
        rw [hdot, Matrix.mul_apply]
        simp only [Fin.sum_univ_one, p, q]
        ring
      change (e (A0 (e.symm (Pi.single j 1)) + rank1 w z (e.symm (Pi.single j 1)))) i =
        (e (A0 (e.symm (Pi.single j 1)))) i + (p * q) i j
      rw [map_add, Pi.add_apply, show (e (rank1 w z (e.symm (Pi.single j 1)))) i =
        ((rank1 w z) (e.symm (Pi.single j 1))) i from rfl, hrank]
    have hfac : M0 + p * q = M0 * (1 + (M0⁻¹ * p) * q) := by
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv M0 hM0_unit, Matrix.one_mul]
    rw [hdet_eq, hmat, hfac, Matrix.det_mul, Matrix.det_one_add_mul_comm]
    congr 1
    rw [Matrix.det_fin_one]
    have hpq : (q * (M0⁻¹ * p)) 0 0 = w * dotProduct (e z) (M0⁻¹.mulVec (e z)) := by
      rw [Matrix.mul_apply, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change q 0 i * (∑ j : Fin d, M0⁻¹ i j * p j 0) =
        w * (e z i * ∑ j : Fin d, M0⁻¹ i j * e z j)
      simp only [p, q]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    change 1 + (q * (M0⁻¹ * p)) 0 0 = 1 + w * dotProduct (e z) (M0⁻¹.mulVec (e z))
    rw [hpq]
  have hquad_bound : ∀ z : EuclideanSpace ℝ (Fin d),
      0 ≤ dotProduct (e z) (M0⁻¹.mulVec (e z)) ∧
      dotProduct (e z) (M0⁻¹.mulVec (e z)) ≤ ‖z‖ ^ 2 / m := by
    intro z
    let y : EuclideanSpace ℝ (Fin d) := e.symm (M0⁻¹.mulVec (e z))
    have hA0y : A0 y = z := by
      apply e.injective
      have hm0_eq : e (A0 y) = M0.mulVec (e y) := by
        have := LinearMap.toMatrix'_mulVec
          (f := e.toLinearMap.comp (A0.toLinearMap.comp e.symm.toLinearMap)) (e y)
        simpa [M0] using this.symm
      rw [hm0_eq, e.apply_symm_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M0 hM0_unit, Matrix.one_mulVec]
    have hdot_eq : dotProduct (e z) (M0⁻¹.mulVec (e z)) = inner ℝ z y := by
      have h1 := hM0_apply (M0⁻¹.mulVec (e z)) (M0⁻¹.mulVec (e z))
      have h2 : M0.mulVec (M0⁻¹.mulVec (e z)) = e z := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M0 hM0_unit, Matrix.one_mulVec]
      rw [h2, dotProduct_comm, hA0y, real_inner_comm] at h1
      exact h1
    have hmy : m * ‖y‖ ^ 2 ≤ inner ℝ z y := by
      have h := hpd y; rwa [hA0y] at h
    refine ⟨?_, ?_⟩
    · rw [hdot_eq]; linarith [mul_nonneg hm.le (sq_nonneg ‖y‖)]
    · rw [hdot_eq]
      have hcs : inner ℝ z y ≤ ‖z‖ * ‖y‖ := real_inner_le_norm z y
      have hnorm_y : m * ‖y‖ ≤ ‖z‖ := by
        by_cases hy0 : ‖y‖ = 0
        · rw [hy0, mul_zero]; exact norm_nonneg z
        · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
          nlinarith
      have hmul := mul_le_mul_of_nonneg_left hnorm_y (norm_nonneg z)
      have hres : m * inner ℝ z y ≤ ‖z‖ ^ 2 := by nlinarith
      exact (le_div_iff₀' hm).mpr hres
  have hd1 := hrank1_det w1 u
  have hd2 := hrank1_det w2 v
  have hq1 := hquad_bound u
  have hq2 := hquad_bound v
  have hpos1 : 0 < 1 + w1 * dotProduct (e u) (M0⁻¹.mulVec (e u)) := by
    linarith [mul_nonneg hw1 hq1.1]
  have hpos2 : 0 < 1 + w2 * dotProduct (e v) (M0⁻¹.mulVec (e v)) := by
    linarith [mul_nonneg hw2 hq2.1]
  refine ⟨by rw [hd1]; exact mul_pos hM0_det_pos hpos1,
          by rw [hd2]; exact mul_pos hM0_det_pos hpos2, ?_⟩
  rw [hd1, hd2, mul_div_mul_left _ _ hM0_det_pos.ne']
  have hnum_le : 1 + w2 * dotProduct (e v) (M0⁻¹.mulVec (e v)) ≤ 1 + c / m := by
    have hvsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    have h1 : dotProduct (e v) (M0⁻¹.mulVec (e v)) ≤ 1 / m :=
      hq2.2.trans (div_le_div_of_nonneg_right hvsq hm.le)
    have h2 : w2 * dotProduct (e v) (M0⁻¹.mulVec (e v)) ≤ c * (1 / m) :=
      mul_le_mul hw2c h1 hq2.1 hc
    linarith [show c * (1 / m) = c / m by ring]
  have hden_ge : 1 ≤ 1 + w1 * dotProduct (e u) (M0⁻¹.mulVec (e u)) := by
    linarith [mul_nonneg hw1 hq1.1]
  exact (div_le_self (by linarith) hden_ge).trans hnum_le

-- === MODULE: M03_Base.lean ===
lemma objPerturbMap_hasFDerivAt_gen {n d : ℕ} (lam delta : ℝ)
    {gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {hessN : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {dloss : ℝ → ℝ}
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (dd : Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin d))
    (hN : HasFDerivAt gradN (hessN f) f)
    (hloss : ∀ i : Fin n,
      ((D i).2 • (D i).1 = 0 ∧ dd i = 0) ∨
      HasDerivAt dloss (dd i) ((D i).2 * inner ℝ f (D i).1)) :
    HasFDerivAt (objPerturbMap lam delta gradN dloss D)
      (-( ((n : ℝ) * lam) • hessN f
        + ∑ i : Fin n,
            ContinuousLinearMap.smulRight
              (((D i).2 ^ 2 * dd i) •
                InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (D i).1)
              (D i).1
        + ((n : ℝ) * delta) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) f := by
  have h1 : HasFDerivAt (fun w => ((n : ℝ) * lam) • gradN w) (((n : ℝ) * lam) • hessN f) f :=
    hN.const_smul ((n : ℝ) * lam)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun w => ((D i).2 * dloss ((D i).2 * inner ℝ w (D i).1)) • (D i).1)
        (ContinuousLinearMap.smulRight
          (((D i).2 ^ 2 * dd i) •
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (D i).1)
          (D i).1) f := by
    intro i _
    rcases hloss i with ⟨hu0, hdd0⟩ | hder
    · have hfn0 : (fun w : EuclideanSpace ℝ (Fin d) =>
          ((D i).2 * dloss ((D i).2 * inner ℝ w (D i).1)) • (D i).1) = fun _ => 0 := by
        ext w j
        have hrew : ((D i).2 * dloss ((D i).2 * inner ℝ w (D i).1)) • (D i).1 =
            dloss ((D i).2 * inner ℝ w (D i).1) • ((D i).2 • (D i).1) := by
          rw [smul_smul, mul_comm]
        rw [hrew, hu0, smul_zero]
      have hclm0 : ContinuousLinearMap.smulRight
          (((D i).2 ^ 2 * dd i) •
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (D i).1)
          (D i).1 = 0 := by simp [hdd0]
      rw [hfn0, hclm0]; exact hasFDerivAt_const 0 f
    · have hi : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => inner ℝ w (D i).1)
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (D i).1) f := by
        have heq : (fun w : EuclideanSpace ℝ (Fin d) => inner ℝ w (D i).1) =
            fun w => InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (D i).1 w := by
          ext w; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
        rw [heq]
        exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (D i).1).hasFDerivAt
      have hlin := hi.const_mul (D i).2
      have hcomp := (hder.comp_hasFDerivAt f hlin).const_mul (D i).2
      have hsm := hcomp.smul_const (D i).1
      refine hsm.congr_fderiv ?_
      ext w j
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
        InnerProductSpace.toDual_apply_apply, PiLp.smul_apply, smul_eq_mul, real_inner_comm (D i).1 w]
      ring
  have h2 := HasFDerivAt.fun_sum hterm
  have h3 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => ((n : ℝ) * delta) • w)
      (((n : ℝ) * delta) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) f :=
    (hasFDerivAt_id f).const_smul ((n : ℝ) * delta)
  have hcomb := (h1.neg.sub h2).sub h3
  have hfn_eq : (fun w : EuclideanSpace ℝ (Fin d) =>
      -(((n : ℝ) * lam) • gradN w) -
        ∑ i : Fin n, ((D i).2 * dloss ((D i).2 * inner ℝ w (D i).1)) • (D i).1 -
        ((n : ℝ) * delta) • w) = objPerturbMap lam delta gradN dloss D := by
    ext w j; dsimp only [objPerturbMap]; simp [neg_smul]
  rw [← hfn_eq]
  refine hcomb.congr_fderiv ?_
  ext w j
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply]
  ring

lemma hess_symm_and_pd {d : ℕ}
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {hessN : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hN : ∀ f, HasGradientAt N (gradN f) f)
    (hH : ∀ f, HasFDerivAt gradN (hessN f) f)
    (hscN : stronglyConvex N 1) (f : EuclideanSpace ℝ (Fin d)) :
    (∀ x y, inner ℝ (hessN f x) y = inner ℝ x (hessN f y)) ∧
    (∀ x, ‖x‖ ^ 2 ≤ inner ℝ (hessN f x) x) := by
  let toD := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  have hdual_fderiv : ∀ y, HasFDerivAt N (toD (gradN y)) y := fun y =>
    hasGradientAt_iff_hasFDerivAt.mp (hN y)
  have hcomp_fderiv : HasFDerivAt (fun y => toD (gradN y)) (toD.toContinuousLinearMap.comp (hessN f)) f :=
    toD.toContinuousLinearMap.hasFDerivAt.comp f (hH f)
  have hsym_raw := second_derivative_symmetric_of_eventually
    (Filter.Eventually.of_forall hdual_fderiv) hcomp_fderiv
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · have h := hsym_raw x y
    simpa [toD, InnerProductSpace.toDual_apply_apply, real_inner_comm] using h
  · -- From stronglyConvex_monotone along f + t • x
    let g : ℝ → ℝ := fun t => inner ℝ (gradN (f + t • x) - gradN f) x
    have hline : HasDerivAt (fun t : ℝ => f + t • x) x 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add f
    have hgrad_line : HasDerivAt (fun t : ℝ => gradN (f + t • x)) (hessN f x) 0 := by
      have hH0 : HasFDerivAt gradN (hessN f) (f + (0 : ℝ) • x) := by simpa using hH f
      exact hH0.comp_hasDerivAt 0 hline
    have hder : HasDerivAt g (inner ℝ (hessN f x) x) 0 := by
      have hsub := hgrad_line.sub_const (gradN f)
      have hc := hsub.inner ℝ (hasDerivAt_const 0 x)
      simpa [g] using hc
    have htend : Filter.Tendsto (fun t : ℝ => t⁻¹ * g t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ (hessN f x) x)) := by
      have h0 := hder.tendsto_slope_zero_right
      simpa [g, smul_eq_mul] using h0
    have hge : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖x‖ ^ 2 ≤ t⁻¹ * g t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hpos : 0 < t := ht
      have hm := stronglyConvex_monotone hN hscN (f + t • x) f
      have hsub : f + t • x - f = t • x := by abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, inner_smul_right, one_mul] at hm
      have hstep : t * ‖x‖ ^ 2 ≤ g t := by
        have h1 : (t * ‖x‖ ^ 2) * t ≤ g t * t := by
          dsimp only [g]; nlinarith
        exact le_of_mul_le_mul_right h1 hpos
      have := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hpos.le)
      have hc : t⁻¹ * (t * ‖x‖ ^ 2) = ‖x‖ ^ 2 := by field_simp [hpos.ne']
      linarith
    exact ge_of_tendsto htend hge

-- Master Objective Perturbation DP lemma covering both globally C^2 losses (Thm 2, Cor 2, Cor 3)
-- and piecewise C^2 losses with a null bad set (Cor 4 Huber)!
lemma objectivePerturb_dp_master {n d : ℕ} (hn : 0 < n)
    {lam eps c : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hc : 0 ≤ c)
    {N : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {hessN : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {loss dloss : ℝ → ℝ}
    (hN : ∀ f, HasGradientAt N (gradN f) f)
    (hHN : ∀ f, HasFDerivAt gradN (hessN f) f)
    (hscN : stronglyConvex N 1)
    (hconv : ConvexOn ℝ Set.univ loss)
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (hlip : ∀ z, |dloss z| ≤ 1)
    {D D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ}
    (hD : validDataset D) (hD' : validDataset D') (hadj : datasetAdjacent D D')
    (bad : Set (EuclideanSpace ℝ (Fin d)))
    (hbad_meas : MeasurableSet bad)
    (hbad_null : MeasureTheory.volume bad = 0)
    (hmap_bad_null :
      MeasureTheory.volume (objPerturbMap lam (objPerturbDelta n lam eps c) gradN dloss D '' bad) = 0)
    (hmap'_bad_null :
      MeasureTheory.volume (objPerturbMap lam (objPerturbDelta n lam eps c) gradN dloss D' '' bad) = 0)
    (hdd_on : ∀ f ∉ bad, ∃ dd : Fin n → ℝ, ∃ dd' : Fin n → ℝ,
      (∀ i : Fin n, 0 ≤ dd i ∧ dd i ≤ c ∧
        ((D i).2 • (D i).1 = 0 ∧ dd i = 0 ∨
          HasDerivAt dloss (dd i) ((D i).2 * inner ℝ f (D i).1))) ∧
      (∀ i : Fin n, 0 ≤ dd' i ∧ dd' i ≤ c ∧
        ((D' i).2 • (D' i).1 = 0 ∧ dd' i = 0 ∨
          HasDerivAt dloss (dd' i) ((D' i).2 * inner ℝ f (D' i).1)))) :
    let delta : ℝ := objPerturbDelta n lam eps c
    let beta : ℝ := objPerturbBeta n lam eps c
    let μ1 := objPerturbMeasure lam delta beta N loss D
    let μ2 := objPerturbMeasure lam delta beta N loss D'
    μ1 Set.univ = 1 ∧ μ2 Set.univ = 1 ∧
    dpPairDef3 eps μ1 μ2 ∧ dpPairDef2 eps μ1 μ2 ∧
    (∃ g1 g2 : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ f, 0 ≤ g1 f ∧ 0 ≤ g2 f) ∧
      (∀ f ∉ bad, 0 < g1 f ∧ 0 < g2 f) ∧
      μ1 = MeasureTheory.volume.withDensity (fun f => ENNReal.ofReal (g1 f)) ∧
      μ2 = MeasureTheory.volume.withDensity (fun f => ENNReal.ofReal (g2 f)) ∧
      (∀ f ∉ bad, Real.exp (-eps) ≤ g1 f / g2 f ∧ g1 f / g2 f ≤ Real.exp eps)) := by
  intro delta beta μ1 μ2
  obtain ⟨hbeta_pos, hdelta_nn, hlamd_pos, hdet_exp⟩ := objPerturb_params_pos hn hlam heps hc
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have halpha_pos := outputPerturbAlpha_pos d hbeta_pos
  have hinv1 := objPerturbMap_leftInverse_sol hn hlam hdelta_nn hN hscN hconv hloss D
  have hinv2 := objPerturbMap_leftInverse_sol hn hlam hdelta_nn hN hscN hconv hloss D'
  have hcont1 := objPerturbSol_continuous hn hlam hdelta_nn hN hscN hconv hloss D
  have hcont2 := objPerturbSol_continuous hn hlam hdelta_nn hN hscN hconv hloss D'
  have hmeas_b : Measurable (fun b : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (outputPerturbDensity d beta b)) := by
    dsimp only [outputPerturbDensity]; fun_prop
  have hmeas1 : Measurable (objPerturbSol lam delta N loss D) := hcont1.measurable
  have hmeas2 : Measurable (objPerturbSol lam delta N loss D') := hcont2.measurable
  let G := objPerturbMap lam delta gradN dloss D
  let H := objPerturbMap lam delta gradN dloss D'
  let dG : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fderiv ℝ G
  let dH : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fderiv ℝ H
  let g1 : EuclideanSpace ℝ (Fin d) → ℝ := fun f =>
    outputPerturbDensity d beta (G f) * |(dG f).det|
  let g2 : EuclideanSpace ℝ (Fin d) → ℝ := fun f =>
    outputPerturbDensity d beta (H f) * |(dH f).det|
  have hG_fderiv : ∀ f ∉ bad, HasFDerivAt G (dG f) f := by
    intro f hf
    obtain ⟨dd, _, hdd, _⟩ := hdd_on f hf
    have hfd := objPerturbMap_hasFDerivAt_gen lam delta D dd f (hHN f) (fun i => (hdd i).2.2)
    have hfd_eq : dG f = _ := hfd.fderiv
    rwa [hfd_eq]
  have hH_fderiv : ∀ f ∉ bad, HasFDerivAt H (dH f) f := by
    intro f hf
    obtain ⟨_, dd', _, hdd'⟩ := hdd_on f hf
    have hfd := objPerturbMap_hasFDerivAt_gen lam delta D' dd' f (hHN f) (fun i => (hdd' i).2.2)
    have hfd_eq : dH f = _ := hfd.fderiv
    rwa [hfd_eq]
  have hG_inj : Function.Injective G := hinv1.1.injective
  have hH_inj : Function.Injective H := hinv2.1.injective
  have hpre1 : ∀ S : Set (EuclideanSpace ℝ (Fin d)), objPerturbSol lam delta N loss D ⁻¹' S = G '' S := by
    intro S; ext b; constructor
    · intro hb; exact ⟨objPerturbSol lam delta N loss D b, hb, hinv1.2 b⟩
    · rintro ⟨f, hf, rfl⟩; change objPerturbSol lam delta N loss D (G f) ∈ S; rw [hinv1.1 f]; exact hf
  have hpre2 : ∀ S : Set (EuclideanSpace ℝ (Fin d)), objPerturbSol lam delta N loss D' ⁻¹' S = H '' S := by
    intro S; ext b; constructor
    · intro hb; exact ⟨objPerturbSol lam delta N loss D' b, hb, hinv2.2 b⟩
    · rintro ⟨f, hf, rfl⟩; change objPerturbSol lam delta N loss D' (H f) ∈ S; rw [hinv2.1 f]; exact hf
  -- Express μ1 S as lintegral over S using change of variables on S \ bad
  have hμ1_eq : ∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S →
      μ1 S = ∫⁻ f in S, ENNReal.ofReal (g1 f) ∂MeasureTheory.volume := by
    intro S hS
    have hSbad : MeasurableSet (S \ bad) := hS.diff hbad_meas
    have hdiff_img : G '' S = (G '' (S \ bad)) ∪ (G '' (S ∩ bad)) := by
      rw [← Set.image_union, Set.diff_union_inter]
    have hnull_sub : MeasureTheory.volume (G '' (S ∩ bad)) = 0 :=
      MeasureTheory.measure_mono_null (Set.image_mono Set.inter_subset_right) hmap_bad_null
    have hnull_wd : outputPerturbMeasure d beta 0 (G '' (S ∩ bad)) = 0 := by
      dsimp only [outputPerturbMeasure]
      exact MeasureTheory.withDensity_absolutelyContinuous _ _ hnull_sub
    have hmap_val : μ1 S = outputPerturbMeasure d beta 0 (G '' (S \ bad)) := by
      dsimp only [μ1, objPerturbMeasure]
      rw [MeasureTheory.Measure.map_apply hmeas1 hS, hpre1 S, hdiff_img]
      apply le_antisymm
      · calc outputPerturbMeasure d beta 0 (G '' (S \ bad) ∪ G '' (S ∩ bad))
            ≤ outputPerturbMeasure d beta 0 (G '' (S \ bad)) +
              outputPerturbMeasure d beta 0 (G '' (S ∩ bad)) := MeasureTheory.measure_union_le _ _
          _ = outputPerturbMeasure d beta 0 (G '' (S \ bad)) := by rw [hnull_wd, add_zero]
      · exact MeasureTheory.measure_mono Set.subset_union_left
    rw [hmap_val]
    dsimp only [outputPerturbMeasure]
    rw [MeasureTheory.withDensity_apply _ (by
      have h1 : G '' (S \ bad) = objPerturbSol lam delta N loss D ⁻¹' (S \ bad) := (hpre1 _).symm
      rw [h1]; exact hmeas1 hSbad)]
    simp only [sub_zero]
    rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul MeasureTheory.volume hSbad
      (fun f hf => (hG_fderiv f hf.2).hasFDerivWithinAt) hG_inj.injOn
      (fun b => ENNReal.ofReal (outputPerturbDensity d beta b))]
    have hcongr : ∫⁻ f in S \ bad, ENNReal.ofReal |(dG f).det| *
        ENNReal.ofReal (outputPerturbDensity d beta (G f)) ∂MeasureTheory.volume =
      ∫⁻ f in S \ bad, ENNReal.ofReal (g1 f) ∂MeasureTheory.volume := by
      refine MeasureTheory.setLIntegral_congr_fun hSbad fun f _ => ?_
      dsimp only [g1, outputPerturbDensity]
      rw [mul_comm, ← ENNReal.ofReal_mul (mul_pos (one_div_pos.mpr halpha_pos) (Real.exp_pos _)).le]
    rw [hcongr]
    have hS_ae : (S \ bad : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[MeasureTheory.volume] S :=
      MeasureTheory.ae_eq_set.mpr ⟨
        MeasureTheory.measure_mono_null (fun f hf => (hf.2 hf.1.1).elim) hbad_null,
        MeasureTheory.measure_mono_null (fun f hf => by by_contra hnb; exact hf.2 ⟨hf.1, hnb⟩) hbad_null⟩
    rw [MeasureTheory.setLIntegral_congr hS_ae]
  have hμ2_eq : ∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S →
      μ2 S = ∫⁻ f in S, ENNReal.ofReal (g2 f) ∂MeasureTheory.volume := by
    intro S hS
    have hSbad : MeasurableSet (S \ bad) := hS.diff hbad_meas
    have hdiff_img : H '' S = (H '' (S \ bad)) ∪ (H '' (S ∩ bad)) := by
      rw [← Set.image_union, Set.diff_union_inter]
    have hnull_sub : MeasureTheory.volume (H '' (S ∩ bad)) = 0 :=
      MeasureTheory.measure_mono_null (Set.image_mono Set.inter_subset_right) hmap'_bad_null
    have hnull_wd : outputPerturbMeasure d beta 0 (H '' (S ∩ bad)) = 0 := by
      dsimp only [outputPerturbMeasure]
      exact MeasureTheory.withDensity_absolutelyContinuous _ _ hnull_sub
    have hmap_val : μ2 S = outputPerturbMeasure d beta 0 (H '' (S \ bad)) := by
      dsimp only [μ2, objPerturbMeasure]
      rw [MeasureTheory.Measure.map_apply hmeas2 hS, hpre2 S, hdiff_img]
      apply le_antisymm
      · calc outputPerturbMeasure d beta 0 (H '' (S \ bad) ∪ H '' (S ∩ bad))
            ≤ outputPerturbMeasure d beta 0 (H '' (S \ bad)) +
              outputPerturbMeasure d beta 0 (H '' (S ∩ bad)) := MeasureTheory.measure_union_le _ _
          _ = outputPerturbMeasure d beta 0 (H '' (S \ bad)) := by rw [hnull_wd, add_zero]
      · exact MeasureTheory.measure_mono Set.subset_union_left
    rw [hmap_val]
    dsimp only [outputPerturbMeasure]
    rw [MeasureTheory.withDensity_apply _ (by
      have h1 : H '' (S \ bad) = objPerturbSol lam delta N loss D' ⁻¹' (S \ bad) := (hpre2 _).symm
      rw [h1]; exact hmeas2 hSbad)]
    simp only [sub_zero]
    rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul MeasureTheory.volume hSbad
      (fun f hf => (hH_fderiv f hf.2).hasFDerivWithinAt) hH_inj.injOn
      (fun b => ENNReal.ofReal (outputPerturbDensity d beta b))]
    have hcongr : ∫⁻ f in S \ bad, ENNReal.ofReal |(dH f).det| *
        ENNReal.ofReal (outputPerturbDensity d beta (H f)) ∂MeasureTheory.volume =
      ∫⁻ f in S \ bad, ENNReal.ofReal (g2 f) ∂MeasureTheory.volume := by
      refine MeasureTheory.setLIntegral_congr_fun hSbad fun f _ => ?_
      dsimp only [g2, outputPerturbDensity]
      rw [mul_comm, ← ENNReal.ofReal_mul (mul_pos (one_div_pos.mpr halpha_pos) (Real.exp_pos _)).le]
    rw [hcongr]
    have hS_ae : (S \ bad : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[MeasureTheory.volume] S :=
      MeasureTheory.ae_eq_set.mpr ⟨
        MeasureTheory.measure_mono_null (fun f hf => (hf.2 hf.1.1).elim) hbad_null,
        MeasureTheory.measure_mono_null (fun f hf => by by_contra hnb; exact hf.2 ⟨hf.1, hnb⟩) hbad_null⟩
    rw [MeasureTheory.setLIntegral_congr hS_ae]
  -- Pointwise bounds outside bad
  have hpw : ∀ f ∉ bad,
      0 < g1 f ∧ 0 < g2 f ∧
      Real.exp (-eps) ≤ g1 f / g2 f ∧ g1 f / g2 f ≤ Real.exp eps := by
    intro f hf
    obtain ⟨dd, dd', hdd, hdd'⟩ := hdd_on f hf
    obtain ⟨k, hk⟩ := hadj
    obtain ⟨hsymN, hpdN⟩ := hess_symm_and_pd hN hHN hscN f
    let r1 (w : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.smulRight (w • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) z) z
    let A0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ((n : ℝ) * lam) • hessN f
      + ∑ i ∈ Finset.univ.erase k,
          r1 ((D i).2 ^ 2 * dd i) (D i).1
      + ((n : ℝ) * delta) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
    have hA_eq : dG f = -(A0 + r1 ((D k).2 ^ 2 * dd k) (D k).1) := by
      have hfd : dG f = _ := (objPerturbMap_hasFDerivAt_gen lam delta D dd f (hHN f) (fun i => (hdd i).2.2)).fderiv
      rw [hfd]
      congr 1
      have hsplit : ∑ i : Fin n, r1 ((D i).2 ^ 2 * dd i) (D i).1 =
          r1 ((D k).2 ^ 2 * dd k) (D k).1 +
          ∑ i ∈ Finset.univ.erase k, r1 ((D i).2 ^ 2 * dd i) (D i).1 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
      dsimp only [A0, r1]
      rw [hsplit]; abel
    have hA'_eq : dH f = -(A0 + r1 ((D' k).2 ^ 2 * dd' k) (D' k).1) := by
      have hfd : dH f = _ := (objPerturbMap_hasFDerivAt_gen lam delta D' dd' f (hHN f) (fun i => (hdd' i).2.2)).fderiv
      rw [hfd]
      congr 1
      have hsum_eq : ∑ i ∈ Finset.univ.erase k, r1 ((D' i).2 ^ 2 * dd' i) (D' i).1 =
          ∑ i ∈ Finset.univ.erase k, r1 ((D i).2 ^ 2 * dd i) (D i).1 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        have hDeq : D' i = D i := hk i hik
        have h1 := (hdd' i).2.2; rw [hDeq] at h1
        have h2 := (hdd i).2.2
        rcases h1 with ⟨hu0, hdd'0⟩ | hder1
        · rcases h2 with ⟨_, hdd0⟩ | _
          · rw [hDeq, hdd'0, hdd0]
          · have hD0 : (D i).2 = 0 ∨ (D i).1 = 0 := smul_eq_zero.mp hu0
            rcases hD0 with hy0 | hx0
            · simp [r1, hDeq, hy0]
            · simp [r1, hDeq, hx0]
        · rcases h2 with ⟨hu0, _⟩ | hder2
          · have hD0 : (D i).2 = 0 ∨ (D i).1 = 0 := smul_eq_zero.mp hu0
            rcases hD0 with hy0 | hx0
            · simp [r1, hDeq, hy0]
            · simp [r1, hDeq, hx0]
          · rw [hDeq, hder1.unique hder2]
      have hsplit : ∑ i : Fin n, r1 ((D' i).2 ^ 2 * dd' i) (D' i).1 =
          r1 ((D' k).2 ^ 2 * dd' k) (D' k).1 +
          ∑ i ∈ Finset.univ.erase k, r1 ((D' i).2 ^ 2 * dd' i) (D' i).1 :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
      dsimp only [A0, r1]
      rw [hsplit, hsum_eq]; abel
    have hsym_A0 : ∀ x y, inner ℝ (A0 x) y = inner ℝ x (A0 y) := by
      intro x y
      dsimp only [A0, r1]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply,
        inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        inner_sum, sum_inner, conj_trivial]
      rw [hsymN x y]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_comm (D i).1 x, real_inner_comm y (D i).1]; ring
    have hpd_A0 : ∀ x, ((n : ℝ) * (lam + delta)) * ‖x‖ ^ 2 ≤ inner ℝ (A0 x) x := by
      intro x
      dsimp only [A0, r1]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply,
        inner_add_left, inner_smul_left, sum_inner, conj_trivial, real_inner_self_eq_norm_sq]
      have h1 : ((n : ℝ) * lam) * ‖x‖ ^ 2 ≤ ((n : ℝ) * lam) * inner ℝ (hessN f x) x :=
        mul_le_mul_of_nonneg_left (hpdN x) (by positivity)
      have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase k,
          ((D i).2 ^ 2 * dd i * inner ℝ (D i).1 x) * inner ℝ (D i).1 x := by
        refine Finset.sum_nonneg fun i _ => ?_
        have hdd_nn : 0 ≤ dd i := (hdd i).1
        have : ((D i).2 ^ 2 * dd i * inner ℝ (D i).1 x) * inner ℝ (D i).1 x =
            (D i).2 ^ 2 * dd i * (inner ℝ (D i).1 x) ^ 2 := by ring
        rw [this]; positivity
      have h0_eq : (n : ℝ) * (lam + delta) * ‖x‖ ^ 2 =
          ((n : ℝ) * lam) * ‖x‖ ^ 2 + 0 + ((n : ℝ) * delta) * ‖x‖ ^ 2 := by ring
      rw [h0_eq]
      exact add_le_add (add_le_add h1 h2) le_rfl
    have hw_bound : ∀ (p : EuclideanSpace ℝ (Fin d) × ℝ) (w : ℝ),
        |p.2| ≤ 1 → 0 ≤ w → w ≤ c → 0 ≤ p.2 ^ 2 * w ∧ p.2 ^ 2 * w ≤ c := by
      intro p w hy hw0 hwc
      have hysq : p.2 ^ 2 ≤ 1 := by nlinarith [abs_nonneg p.2, sq_abs p.2]
      exact ⟨by positivity, by nlinarith [sq_nonneg p.2]⟩
    have hwk := hw_bound (D k) (dd k) (hD k).2 (hdd k).1 (hdd k).2.1
    have hwk' := hw_bound (D' k) (dd' k) (hD' k).2 (hdd' k).1 (hdd' k).2.1
    have hdet12 := symmPD_rank1_det_ratio (by positivity : 0 < (n : ℝ) * (lam + delta)) hc
      A0 hsym_A0 hpd_A0 (D k).1 (D' k).1 (hD k).1 (hD' k).1
      ((D k).2 ^ 2 * dd k) ((D' k).2 ^ 2 * dd' k) hwk.1 hwk'.1 hwk'.2
    have hdet21 := symmPD_rank1_det_ratio (by positivity : 0 < (n : ℝ) * (lam + delta)) hc
      A0 hsym_A0 hpd_A0 (D' k).1 (D k).1 (hD' k).1 (hD k).1
      ((D' k).2 ^ 2 * dd' k) ((D k).2 ^ 2 * dd k) hwk'.1 hwk.1 hwk.2
    have habs_det_neg : ∀ (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
        |(-L).det| = |L.det| := by
      intro L
      have hneg : (-L).toLinearMap = (-1 : ℝ) • L.toLinearMap := by ext x; simp
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, hneg,
        LinearMap.det_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have habs_G : |(dG f).det| = (A0 + r1 ((D k).2 ^ 2 * dd k) (D k).1).det := by
      rw [hA_eq, habs_det_neg, abs_of_pos hdet12.1]
    have habs_H : |(dH f).det| = (A0 + r1 ((D' k).2 ^ 2 * dd' k) (D' k).1).det := by
      rw [hA'_eq, habs_det_neg, abs_of_pos hdet12.2.1]
    -- Bound ||G f - H f|| <= 2
    have hGH_norm : ‖G f - H f‖ ≤ 2 := by
      have hdiff : G f - H f =
          ((D' k).2 * dloss ((D' k).2 * inner ℝ f (D' k).1)) • (D' k).1 -
          ((D k).2 * dloss ((D k).2 * inner ℝ f (D k).1)) • (D k).1 := by
        dsimp only [G, H, objPerturbMap]
        have hsum_d :
            ∑ i : Fin n, ((D' i).2 * dloss ((D' i).2 * inner ℝ f (D' i).1)) • (D' i).1 -
            ∑ i : Fin n, ((D i).2 * dloss ((D i).2 * inner ℝ f (D i).1)) • (D i).1 =
            ((D' k).2 * dloss ((D' k).2 * inner ℝ f (D' k).1)) • (D' k).1 -
            ((D k).2 * dloss ((D k).2 * inner ℝ f (D k).1)) • (D k).1 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
          · intro i _ hik; rw [hk i hik, sub_self]
          · intro h; exact (h (Finset.mem_univ k)).elim
        rw [← hsum_d]; abel
      have hterm : ∀ (p : EuclideanSpace ℝ (Fin d) × ℝ),
          ‖p.1‖ ≤ 1 → |p.2| ≤ 1 → ‖(p.2 * dloss (p.2 * inner ℝ f p.1)) • p.1‖ ≤ 1 := by
        intro p hx hy
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have h1 : |p.2| * |dloss (p.2 * inner ℝ f p.1)| ≤ 1 * 1 :=
          mul_le_mul hy (hlip _) (abs_nonneg _) (by norm_num)
        have h2 : (|p.2| * |dloss (p.2 * inner ℝ f p.1)|) * ‖p.1‖ ≤ 1 * 1 :=
          mul_le_mul (by linarith) hx (norm_nonneg _) (by norm_num)
        linarith
      rw [hdiff]
      have htri := norm_sub_le
        (((D' k).2 * dloss ((D' k).2 * inner ℝ f (D' k).1)) • (D' k).1)
        (((D k).2 * dloss ((D k).2 * inner ℝ f (D k).1)) • (D k).1)
      linarith [hterm (D' k) (hD' k).1 (hD' k).2, hterm (D k) (hD k).1 (hD k).2]
    have hdens_ratio_le : outputPerturbDensity d beta (G f) / outputPerturbDensity d beta (H f) ≤
        Real.exp (2 * beta) := by
      dsimp only [outputPerturbDensity]
      rw [mul_div_mul_left _ _ (by positivity : (1 / outputPerturbAlpha d beta) ≠ 0), ← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      have htri : ‖H f‖ - ‖G f‖ ≤ ‖G f - H f‖ := by
        have := norm_sub_norm_le (H f) (G f); rwa [norm_sub_rev] at this
      have hmul := mul_le_mul_of_nonneg_left (htri.trans hGH_norm) hbeta_pos.le
      linarith
    have hdens_ratio_ge : Real.exp (-(2 * beta)) ≤
        outputPerturbDensity d beta (G f) / outputPerturbDensity d beta (H f) := by
      dsimp only [outputPerturbDensity]
      rw [mul_div_mul_left _ _ (by positivity : (1 / outputPerturbAlpha d beta) ≠ 0), ← Real.exp_sub]
      apply Real.exp_le_exp.mpr
      have htri : ‖G f‖ - ‖H f‖ ≤ ‖G f - H f‖ := norm_sub_norm_le (G f) (H f)
      have hmul := mul_le_mul_of_nonneg_left (htri.trans hGH_norm) hbeta_pos.le
      linarith
    have hdet_fac_le : 1 + c / ((n : ℝ) * (lam + delta)) ≤ Real.exp (eps - 2 * beta) := by
      have hnn : 0 ≤ c / ((n : ℝ) * (lam + delta)) := by positivity
      have hsq : 1 + c / ((n : ℝ) * (lam + delta)) ≤ (1 + c / ((n : ℝ) * (lam + delta))) ^ 2 := by
        nlinarith
      exact hsq.trans hdet_exp
    have hdet_up : |(dH f).det| / |(dG f).det| ≤ Real.exp (eps - 2 * beta) := by
      rw [habs_G, habs_H]; exact hdet12.2.2.trans hdet_fac_le
    have hdet_dn : Real.exp (-(eps - 2 * beta)) ≤ |(dH f).det| / |(dG f).det| := by
      have hrev : |(dG f).det| / |(dH f).det| ≤ Real.exp (eps - 2 * beta) := by
        rw [habs_G, habs_H]; exact hdet21.2.2.trans hdet_fac_le
      have hposG : 0 < |(dG f).det| := by rw [habs_G]; exact hdet12.1
      have hposH : 0 < |(dH f).det| := by rw [habs_H]; exact hdet12.2.1
      rw [Real.exp_neg, inv_eq_one_div]
      rw [div_le_div_iff₀ (Real.exp_pos _) hposG]
      rw [div_le_iff₀ hposH] at hrev
      linarith
    have hg1_pos : 0 < g1 f := by
      dsimp only [g1]; rw [habs_G]
      exact mul_pos (mul_pos (one_div_pos.mpr halpha_pos) (Real.exp_pos _)) hdet12.1
    have hg2_pos : 0 < g2 f := by
      dsimp only [g2]; rw [habs_H]
      exact mul_pos (mul_pos (one_div_pos.mpr halpha_pos) (Real.exp_pos _)) hdet12.2.1
    have hsplit_ratio : g1 f / g2 f =
        (outputPerturbDensity d beta (G f) / outputPerturbDensity d beta (H f)) *
        (|(dG f).det| / |(dH f).det|) := by
      dsimp only [g1, g2]; ring
    have hrev_up : |(dG f).det| / |(dH f).det| ≤ Real.exp (eps - 2 * beta) := by
      rw [habs_G, habs_H]; exact hdet21.2.2.trans hdet_fac_le
    have hrev_dn : Real.exp (-(eps - 2 * beta)) ≤ |(dG f).det| / |(dH f).det| := by
      have hposG : 0 < |(dG f).det| := by rw [habs_G]; exact hdet12.1
      have hposH : 0 < |(dH f).det| := by rw [habs_H]; exact hdet12.2.1
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hposH]
      rw [div_le_iff₀ hposG] at hdet_up
      linarith
    refine ⟨hg1_pos, hg2_pos, ?_, ?_⟩
    · rw [hsplit_ratio]
      calc Real.exp (-eps) = Real.exp (-(2 * beta)) * Real.exp (-(eps - 2 * beta)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ (outputPerturbDensity d beta (G f) / outputPerturbDensity d beta (H f)) *
            (|(dG f).det| / |(dH f).det|) :=
          mul_le_mul hdens_ratio_ge hrev_dn (Real.exp_pos _).le (div_nonneg
            (mul_pos (one_div_pos.mpr halpha_pos) (Real.exp_pos _)).le
            (mul_pos (one_div_pos.mpr halpha_pos) (Real.exp_pos _)).le)
    · rw [hsplit_ratio]
      calc (outputPerturbDensity d beta (G f) / outputPerturbDensity d beta (H f)) *
            (|(dG f).det| / |(dH f).det|)
          ≤ Real.exp (2 * beta) * Real.exp (eps - 2 * beta) :=
            mul_le_mul hdens_ratio_le hrev_up (by positivity) (Real.exp_pos _).le
        _ = Real.exp eps := by rw [← Real.exp_add]; congr 1; ring
  have hμ1_univ : μ1 Set.univ = 1 := by
    dsimp only [μ1, objPerturbMeasure]
    rw [MeasureTheory.Measure.map_apply hmeas1 MeasurableSet.univ, Set.preimage_univ,
      outputPerturbMeasure_univ d hbeta_pos 0]
  have hμ2_univ : μ2 Set.univ = 1 := by
    dsimp only [μ2, objPerturbMeasure]
    rw [MeasureTheory.Measure.map_apply hmeas2 MeasurableSet.univ, Set.preimage_univ,
      outputPerturbMeasure_univ d hbeta_pos 0]
  have hdp3 : dpPairDef3 eps μ1 μ2 := by
    intro S hS
    rw [hμ1_eq S hS, hμ2_eq S hS]
    have hSbad : MeasurableSet (S \ bad) := hS.diff hbad_meas
    have hS_ae : (S \ bad : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[MeasureTheory.volume] S :=
      MeasureTheory.ae_eq_set.mpr ⟨
        MeasureTheory.measure_mono_null (fun f hf => (hf.2 hf.1.1).elim) hbad_null,
        MeasureTheory.measure_mono_null (fun f hf => by by_contra hnb; exact hf.2 ⟨hf.1, hnb⟩) hbad_null⟩
    rw [← MeasureTheory.setLIntegral_congr hS_ae (f := fun f => ENNReal.ofReal (g1 f)),
      ← MeasureTheory.setLIntegral_congr hS_ae (f := fun f => ENNReal.ofReal (g2 f)),
      ← MeasureTheory.lintegral_const_mul', ← MeasureTheory.lintegral_const_mul']
    · refine ⟨?_, ?_⟩
      · refine MeasureTheory.setLIntegral_mono_ae' hSbad (Filter.Eventually.of_forall fun f hf => ?_)
        obtain ⟨_, hg2p, hlo, _⟩ := hpw f hf.2
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hg2p).mp hlo)
      · refine MeasureTheory.setLIntegral_mono_ae' hSbad (Filter.Eventually.of_forall fun f hf => ?_)
        obtain ⟨_, hg2p, _, hhi⟩ := hpw f hf.2
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hg2p).mp hhi)
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.ofReal_ne_top
  have hwd1 : μ1 = MeasureTheory.volume.withDensity (fun f => ENNReal.ofReal (g1 f)) := by
    ext S hS; rw [hμ1_eq S hS, MeasureTheory.withDensity_apply _ hS]
  have hwd2 : μ2 = MeasureTheory.volume.withDensity (fun f => ENNReal.ofReal (g2 f)) := by
    ext S hS; rw [hμ2_eq S hS, MeasureTheory.withDensity_apply _ hS]
  refine ⟨hμ1_univ, hμ2_univ, hdp3, dpPairDef2_of_dpPairDef3 hdp3, g1, g2,
    fun f => ⟨mul_nonneg (mul_pos (one_div_pos.mpr halpha_pos) (Real.exp_pos _)).le (abs_nonneg _),
      mul_nonneg (mul_pos (one_div_pos.mpr halpha_pos) (Real.exp_pos _)).le (abs_nonneg _)⟩,
    fun f hf => ⟨(hpw f hf).1, (hpw f hf).2.1⟩,
    hwd1, hwd2, fun f hf => ⟨(hpw f hf).2.2.1, (hpw f hf).2.2.2⟩⟩

lemma deriv_mono_of_convexOn {f df : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hd : ∀ z, HasDerivAt f (df z) z) :
    Monotone df := by
  intro x y hxy
  by_cases heq : x = y
  · subst heq; exact le_rfl
  have hlt : x < y := lt_of_le_of_ne hxy heq
  have hyx : 0 < y - x := sub_pos.mpr hlt
  have hleft : df x ≤ (f y - f x) / (y - x) := by
    have hlim : Filter.Tendsto (fun t : ℝ => t⁻¹ * (f (x + t) - f x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (df x)) := by
      simpa [smul_eq_mul] using (hd x).tendsto_slope_zero_right
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hyx] with t ⟨ht0, htyx⟩
    set a : ℝ := t / (y - x)
    have ha0 : 0 ≤ a := div_nonneg ht0.le hyx.le
    have ha1 : 0 ≤ 1 - a := by have : a ≤ 1 := (div_le_one hyx).mpr htyx.le; linarith
    have hcomb := hconv.2 (Set.mem_univ y) (Set.mem_univ x) ha0 ha1 (by ring)
    simp only [smul_eq_mul] at hcomb
    have harg : a * y + (1 - a) * x = x + t := by dsimp only [a]; field_simp [hyx.ne']; ring
    rw [harg] at hcomb
    have hstep : f (x + t) - f x ≤ a * (f y - f x) := by linarith
    have hm := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr ht0.le)
    have hsimp : t⁻¹ * (a * (f y - f x)) = (f y - f x) / (y - x) := by
      dsimp only [a]; field_simp [ht0.ne', hyx.ne']
    linarith
  have hright : (f y - f x) / (y - x) ≤ df y := by
    have hlim : Filter.Tendsto (fun t : ℝ => t⁻¹ * (f y - f (y - t)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (df y)) := by
      have h0 := (hd y).tendsto_slope_zero_left
      have htneg : Filter.Tendsto (fun t : ℝ => -t) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Iio 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => neg_lt_zero.mpr (Set.mem_Ioi.mp ht))
      have hneg := h0.comp htneg
      refine hneg.congr fun t => ?_
      simp only [Function.comp_apply, smul_eq_mul, inv_neg, sub_eq_add_neg]
      ring
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hyx] with t ⟨ht0, htyx⟩
    set a : ℝ := t / (y - x)
    have ha0 : 0 ≤ a := div_nonneg ht0.le hyx.le
    have ha1 : 0 ≤ 1 - a := by have : a ≤ 1 := (div_le_one hyx).mpr htyx.le; linarith
    have hcomb := hconv.2 (Set.mem_univ x) (Set.mem_univ y) ha0 ha1 (by ring)
    simp only [smul_eq_mul] at hcomb
    have harg : a * x + (1 - a) * y = y - t := by dsimp only [a]; field_simp [hyx.ne']; ring
    rw [harg] at hcomb
    have hstep : a * (f y - f x) ≤ f y - f (y - t) := by linarith
    have hm := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr ht0.le)
    have hsimp : t⁻¹ * (a * (f y - f x)) = (f y - f x) / (y - x) := by
      dsimp only [a]; field_simp [ht0.ne', hyx.ne']
    linarith
  exact hleft.trans hright

theorem aux_prove_claim_4 : aux_claim_4 := by
  intro n d hn lam eps c hlam heps hc N gradN hessN loss dloss ddloss hN hHN hscN hconv hloss hddloss hlip hlip2
  dsimp only
  obtain ⟨hbeta_pos, _, hlamd_pos, _⟩ := objPerturb_params_pos hn hlam heps hc
  have hint := integrable_exp_neg_mul_norm d hbeta_pos
  have halpha_pos := outputPerturbAlpha_pos d hbeta_pos
  refine ⟨hbeta_pos, hlamd_pos, hint, halpha_pos, ?_⟩
  intro D D' hD hD' hadj
  have hdelta_nn : 0 ≤ objPerturbDelta n lam eps c :=
    (objPerturb_params_pos hn hlam heps hc).2.1
  refine ⟨objPerturb_bijection hn hlam hdelta_nn hN hscN hconv hloss D,
    objPerturb_bijection hn hlam hdelta_nn hN hscN hconv hloss D', ?_⟩
  have hdd_nonneg : ∀ z, 0 ≤ ddloss z := by
    intro z
    have hmono : Monotone dloss := deriv_mono_of_convexOn hconv hloss
    by_contra hneg; push_neg at hneg
    have hlt := (hddloss z).tendsto_slope_zero_right
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t⁻¹ * (dloss (z + t) - dloss z) < 0 := by
      exact (hlt.eventually (gt_mem_nhds hneg)).mono fun t ht => by simpa [smul_eq_mul] using ht
    obtain ⟨t, ht_neg, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
    have htp : 0 < t := ht_pos
    have hge : dloss z ≤ dloss (z + t) := hmono (by linarith)
    have hnn : 0 ≤ t⁻¹ * (dloss (z + t) - dloss z) :=
      mul_nonneg (inv_nonneg.mpr htp.le) (by linarith)
    linarith
  have hm := objectivePerturb_dp_master hn hlam heps hc hN hHN hscN hconv hloss hlip hD hD' hadj
    ∅ MeasurableSet.empty MeasureTheory.measure_empty (by simp) (by simp)
    (fun f _ => ⟨fun i => ddloss ((D i).2 * inner ℝ f (D i).1),
      fun i => ddloss ((D' i).2 * inner ℝ f (D' i).1),
      fun i => ⟨hdd_nonneg _, (abs_le.mp (hlip2 _)).2, Or.inr (hddloss _)⟩,
      fun i => ⟨hdd_nonneg _, (abs_le.mp (hlip2 _)).2, Or.inr (hddloss _)⟩⟩)
  dsimp only at hm
  obtain ⟨h1, h2, h3, h4, g1, g2, _, hpos, hwd1, hwd2, hrat⟩ := hm
  exact ⟨h1, h2, h3, h4, g1, g2, fun f => hpos f (Set.notMem_empty f), hwd1, hwd2,
    fun f => hrat f (Set.notMem_empty f)⟩

-- ============================================================================
-- Section E: Block 3 - Corollaries 2, 3, 4 (Logistic, Smooth Hinge, Huber)
-- ============================================================================

lemma hess_l2Reg {d : ℕ} (f : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) f :=
  hasFDerivAt_id f

lemma convexOn_of_monotone_deriv {f df : ℝ → ℝ}
    (hd : ∀ z, HasDerivAt f (df z) z) (hmono : Monotone df) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hcore : ∀ (u v s t : ℝ), u < v → 0 ≤ s → 0 ≤ t → s + t = 1 →
      f (s * u + t * v) ≤ s * f u + t * f v := by
    intro u v s t hlt hs ht hst
    by_cases hs0 : s = 0
    · subst hs0; have ht1 : t = 1 := by linarith
      rw [ht1]; simp
    by_cases ht0 : t = 0
    · subst ht0; have hs1 : s = 1 := by linarith
      rw [hs1]; simp
    have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    set z : ℝ := s * u + t * v
    have hzu_eq : z - u = t * (v - u) := by dsimp only [z]; linear_combination u * hst
    have hvz_eq : v - z = s * (v - u) := by dsimp only [z]; linear_combination -v * hst
    have hvu : 0 < v - u := sub_pos.mpr hlt
    have huz : u < z := by linarith [mul_pos htp hvu]
    have hzv : z < v := by linarith [mul_pos hsp hvu]
    obtain ⟨c1, ⟨_, hc1_hi⟩, hs1⟩ := exists_deriv_eq_slope f huz
      (fun r _ => (hd r).continuousAt.continuousWithinAt)
      (fun r _ => (hd r).differentiableAt.differentiableWithinAt)
    obtain ⟨c2, ⟨hc2_lo, _⟩, hs2⟩ := exists_deriv_eq_slope f hzv
      (fun r _ => (hd r).continuousAt.continuousWithinAt)
      (fun r _ => (hd r).differentiableAt.differentiableWithinAt)
    rw [(hd c1).deriv] at hs1
    rw [(hd c2).deriv] at hs2
    have hle : df c1 ≤ df c2 := hmono (hc1_hi.le.trans hc2_lo.le)
    rw [hs1, hs2, div_le_div_iff₀ (sub_pos.mpr huz) (sub_pos.mpr hzv), hzu_eq, hvz_eq] at hle
    have hmul : (f z - f u) * s ≤ (f v - f z) * t := by
      have h1 : ((f z - f u) * s) * (v - u) ≤ ((f v - f z) * t) * (v - u) := by linarith
      exact le_of_mul_le_mul_right h1 hvu
    have hfz : (s + t) * f z ≤ s * f u + t * f v := by linarith
    rwa [hst, one_mul] at hfz
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact hcore x y a b hlt ha hb hab
  · have : a * x + b * x = x := by linear_combination x * hab
    rw [this]; linear_combination -f x * hab
  · rw [add_comm (a * x), add_comm (a * f x)]
    exact hcore y x b a hgt hb ha (by linarith)

-- === MODULE: M04_Base.lean ===
lemma lrLoss_props :
    ConvexOn ℝ Set.univ lrLoss ∧
    (∀ z, HasDerivAt lrLoss (-1 / (1 + Real.exp z)) z) ∧
    (∀ z, HasDerivAt (fun t => -1 / (1 + Real.exp t))
      (Real.exp z / (1 + Real.exp z) ^ 2) z) ∧
    (∀ z, |-1 / (1 + Real.exp z)| ≤ 1) ∧
    (∀ z, |Real.exp z / (1 + Real.exp z) ^ 2| ≤ 1 / 4) ∧
    (∀ z, 0 ≤ lrLoss z) := by
  have hd1 : ∀ z, HasDerivAt lrLoss (-1 / (1 + Real.exp z)) z := by
    intro z
    have he : HasDerivAt (fun t : ℝ => 1 + Real.exp (-t)) (-Real.exp (-z)) z := by
      simpa using ((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).const_add 1
    have hl := he.log (by positivity)
    exact hl.congr_deriv (by
      have hpos : 0 < Real.exp z := Real.exp_pos z
      rw [Real.exp_neg]; field_simp [hpos.ne']; ring)
  have hd2 : ∀ z, HasDerivAt (fun t => -1 / (1 + Real.exp t))
      (Real.exp z / (1 + Real.exp z) ^ 2) z := by
    intro z
    have he : HasDerivAt (fun t : ℝ => 1 + Real.exp t) (Real.exp z) z :=
      (Real.hasDerivAt_exp z).const_add 1
    have h := (hasDerivAt_const z (-1 : ℝ)).div he (by positivity)
    convert h using 1; ring
  have hlip2 : ∀ z, |Real.exp z / (1 + Real.exp z) ^ 2| ≤ 1 / 4 := by
    intro z
    have hpos : 0 < Real.exp z := Real.exp_pos z
    rw [abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (1 - Real.exp z)]
  have hmono : Monotone (fun t => -1 / (1 + Real.exp t)) :=
    monotone_of_deriv_nonneg (fun z => (hd2 z).differentiableAt)
      (fun z => by rw [(hd2 z).deriv]; positivity)
  have hconv : ConvexOn ℝ Set.univ lrLoss :=
    convexOn_of_monotone_deriv hd1 hmono
  have hlip1 : ∀ z, |-1 / (1 + Real.exp z)| ≤ 1 := by
    intro z
    have hpos : 0 < Real.exp z := Real.exp_pos z
    rw [show -1 / (1 + Real.exp z) = -(1 / (1 + Real.exp z)) by ring, abs_neg,
      abs_of_pos (by positivity), div_le_one (by positivity)]
    linarith
  have hnn : ∀ z, 0 ≤ lrLoss z := fun z =>
    Real.log_nonneg (by linarith [Real.exp_pos (-z)])
  exact ⟨hconv, hd1, hd2, hlip1, hlip2, hnn⟩

theorem aux_prove_claim_6 : aux_claim_6 := by
  intro n d hn lam eps hlam heps D D' hD hD' hadj
  dsimp only
  obtain ⟨hconv, hd1, hd2, hlip1, hlip2, _⟩ := lrLoss_props
  have hc3 := aux_prove_claim_3 n d hn lam eps hlam heps l2Reg id lrLoss _
    hasGradientAt_l2Reg stronglyConvex_l2Reg hconv hd1 hlip1
  dsimp only at hc3
  have hc3d := hc3.2.2 D D' hD hD' hadj
  obtain ⟨f1, hf1, huniq1⟩ := hc3d.1
  obtain ⟨f2, hf2, huniq2⟩ := hc3d.2.1
  have hu1 : ∃! f, ∀ w, ermObj lam l2Reg lrLoss D f ≤ ermObj lam l2Reg lrLoss D w := ⟨f1, hf1, huniq1⟩
  have hu2 : ∃! f, ∀ w, ermObj lam l2Reg lrLoss D' f ≤ ermObj lam l2Reg lrLoss D' w := ⟨f2, hf2, huniq2⟩
  have he1 : ermSol lam l2Reg lrLoss D = f1 := by
    dsimp only [ermSol]; rw [dif_pos hu1]
    exact huniq1 _ (Classical.choose_spec hu1).1
  have he2 : ermSol lam l2Reg lrLoss D' = f2 := by
    dsimp only [ermSol]; rw [dif_pos hu2]
    exact huniq2 _ (Classical.choose_spec hu2).1
  have hout := hc3d.2.2 f1 f2 hf1 hf2
  have hdp1 : dpPairDef3 eps
      (outputPerturbMeasure d ((n : ℝ) * lam * eps / 2) f1)
      (outputPerturbMeasure d ((n : ℝ) * lam * eps / 2) f2) :=
    fun S hS => ⟨(hout.2.2.2 S hS).1, (hout.2.2.2 S hS).2.1⟩
  have hc4 := aux_prove_claim_4 n d hn lam eps (1 / 4) hlam heps (by norm_num)
    l2Reg id (fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
    lrLoss (fun t => -1 / (1 + Real.exp t)) (fun z => Real.exp z / (1 + Real.exp z) ^ 2)
    hasGradientAt_l2Reg hess_l2Reg stronglyConvex_l2Reg hconv hd1 hd2 hlip1 hlip2
  dsimp only at hc4
  have hc4d := hc4.2.2.2.2 D D' hD hD' hadj
  rw [he1, he2]
  exact ⟨hout.1, hout.2.1, hdp1, dpPairDef2_of_dpPairDef3 hdp1,
    hc4d.2.2.1, hc4d.2.2.2.1, hc4d.2.2.2.2.1, hc4d.2.2.2.2.2.1⟩

lemma smoothHingeLoss_props {h : ℝ} (hh : 0 < h) :
    let d1 (z : ℝ) : ℝ :=
      if 1 + h < z then 0
      else if |1 - z| ≤ h then
        (1 - z) ^ 3 / (4 * h ^ 3) - 3 * (1 - z) / (4 * h) - 1 / 2
      else -1
    let d2 (z : ℝ) : ℝ :=
      if 1 + h < z then 0
      else if |1 - z| ≤ h then
        -3 * (1 - z) ^ 2 / (4 * h ^ 3) + 3 / (4 * h)
      else 0
    ConvexOn ℝ Set.univ (smoothHingeLoss h) ∧
    (∀ z, HasDerivAt (smoothHingeLoss h) (d1 z) z) ∧
    (∀ z, HasDerivAt d1 (d2 z) z) ∧
    (∀ z, |d1 z| ≤ 1) ∧
    (∀ z, |d2 z| ≤ 3 / (4 * h)) := by
  intro d1 d2
  let p (z : ℝ) : ℝ :=
    -((1 - z) ^ 4) / (16 * h ^ 3) + 3 * (1 - z) ^ 2 / (8 * h) + (1 - z) / 2 + 3 * h / 16
  let q (z : ℝ) : ℝ := (1 - z) ^ 3 / (4 * h ^ 3) - 3 * (1 - z) / (4 * h) - 1 / 2
  let r (z : ℝ) : ℝ := -3 * (1 - z) ^ 2 / (4 * h ^ 3) + 3 / (4 * h)
  have hp_der : ∀ z, HasDerivAt p (q z) z := by
    intro z
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) z :=
      ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).congr_deriv (by ring)
    have ht1 := ((h1.pow 4).neg).div_const (16 * h ^ 3)
    have ht2 := ((h1.pow 2).const_mul 3).div_const (8 * h)
    have ht3 := h1.div_const 2
    have hsum := ((ht1.add ht2).add ht3).add_const (3 * h / 16)
    have hval : (-(((4 : ℕ) : ℝ) * (1 - z) ^ 3 * (-1)) / (16 * h ^ 3) +
        3 * (((2 : ℕ) : ℝ) * (1 - z) ^ 1 * (-1)) / (8 * h) + (-1) / 2) = q z := by
      dsimp only [q]; push_cast; field_simp [hh.ne']; ring
    exact hsum.congr_deriv hval
  have hq_der : ∀ z, HasDerivAt q (r z) z := by
    intro z
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) z :=
      ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).congr_deriv (by ring)
    have ht1 := (h1.pow 3).div_const (4 * h ^ 3)
    have ht2 := (h1.const_mul 3).div_const (4 * h)
    have hsum := (ht1.sub ht2).sub_const (1 / 2 : ℝ)
    have hval : ((3 : ℕ) : ℝ) * (1 - z) ^ 2 * (-1) / (4 * h ^ 3) - 3 * (-1) / (4 * h) = r z := by
      dsimp only [r]; push_cast; field_simp [hh.ne']; ring
    exact hsum.congr_deriv hval
  have habs_le : ∀ z, |1 - z| ≤ h ↔ 1 - h ≤ z ∧ z ≤ 1 + h := fun z => by
    rw [abs_le]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  have hpiece : ∀ (f fL fM fR : ℝ → ℝ) (dL dM dR : ℝ → ℝ),
      (∀ z, f z = if 1 + h < z then fR z else if |1 - z| ≤ h then fM z else fL z) →
      (∀ z, HasDerivAt fL (dL z) z) →
      (∀ z, HasDerivAt fM (dM z) z) →
      (∀ z, HasDerivAt fR (dR z) z) →
      fM (1 - h) = fL (1 - h) → fM (1 + h) = fR (1 + h) →
      dM (1 - h) = dL (1 - h) → dM (1 + h) = dR (1 + h) →
      ∀ z, HasDerivAt f (if 1 + h < z then dR z else if |1 - z| ≤ h then dM z else dL z) z := by
    intro f fL fM fR dL dM dR hf hdL hdM hdR hvL hvR hddL hddR z
    have hval_hi : ¬ (1 + h < 1 + h) ∧ |1 - (1 + h)| ≤ h := ⟨lt_irrefl _, by rw [habs_le]; constructor <;> linarith⟩
    have hval_lo : ¬ (1 + h < 1 - h) ∧ |1 - (1 - h)| ≤ h := ⟨by linarith, by rw [habs_le]; constructor <;> linarith⟩
    by_cases hhi : 1 + h < z
    · rw [if_pos hhi]
      refine (hdR z).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hhi] with t ht
      rw [hf t]; simp only [show 1 + h < t from ht, ite_true]
    · by_cases heq_hi : z = 1 + h
      · subst heq_hi
        rw [if_neg hval_hi.1, if_pos hval_hi.2, hddR]
        have hwL : HasDerivWithinAt f (dR (1 + h)) (Set.Icc (1 - h) (1 + h)) (1 + h) :=
          (hddR ▸ hdM (1 + h)).hasDerivWithinAt.congr
            (fun t ht => by rw [hf t, if_neg (not_lt.mpr ht.2), if_pos ((habs_le t).mpr ht)])
            (by rw [hf, if_neg hval_hi.1, if_pos hval_hi.2])
        have hwR : HasDerivWithinAt f (dR (1 + h)) (Set.Ici (1 + h)) (1 + h) :=
          (hdR (1 + h)).hasDerivWithinAt.congr
            (fun t ht => by
              by_cases ht_eq : t = 1 + h
              · subst ht_eq; rw [hf, if_neg hval_hi.1, if_pos hval_hi.2, hvR]
              · rw [hf t, if_pos (lt_of_le_of_ne ht (Ne.symm ht_eq))])
            (by rw [hf, if_neg hval_hi.1, if_pos hval_hi.2, hvR])
        have hmem : Set.Icc (1 - h) (1 + h) ∪ Set.Ici (1 + h) ∈ nhds (1 + h) :=
          Filter.mem_of_superset (isOpen_Ioi.mem_nhds (show 1 - h < 1 + h by linarith))
            (fun t ht => if hle : t ≤ 1 + h then Or.inl ⟨(Set.mem_Ioi.mp ht).le, hle⟩ else Or.inr (le_of_not_ge hle))
        exact (hwL.union hwR).hasDerivAt hmem
      · have hlt_hi : z < 1 + h := lt_of_le_of_ne (not_lt.mp hhi) heq_hi
        by_cases hlo : 1 - h < z
        · rw [if_neg hhi, if_pos ((habs_le z).mpr ⟨hlo.le, hlt_hi.le⟩)]
          refine (hdM z).congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hlo, hlt_hi⟩] with t ht
          rw [hf t, if_neg (not_lt.mpr ht.2.le), if_pos ((habs_le t).mpr ⟨ht.1.le, ht.2.le⟩)]
        · by_cases heq_lo : z = 1 - h
          · subst heq_lo
            rw [if_neg hval_lo.1, if_pos hval_lo.2, hddL]
            have hwL : HasDerivWithinAt f (dL (1 - h)) (Set.Iic (1 - h)) (1 - h) :=
              (hdL (1 - h)).hasDerivWithinAt.congr
                (fun t ht => by
                  by_cases ht_eq : t = 1 - h
                  · subst ht_eq; rw [hf, if_neg hval_lo.1, if_pos hval_lo.2, hvL]
                  · have hlt_t : t < 1 - h := lt_of_le_of_ne ht ht_eq
                    rw [hf t, if_neg (by linarith : ¬ 1 + h < t),
                      if_neg (by rw [habs_le]; intro ⟨a, _⟩; linarith)])
                (by rw [hf, if_neg hval_lo.1, if_pos hval_lo.2, hvL])
            have hwR : HasDerivWithinAt f (dL (1 - h)) (Set.Icc (1 - h) (1 + h)) (1 - h) :=
              (hddL ▸ hdM (1 - h)).hasDerivWithinAt.congr
                (fun t ht => by rw [hf t, if_neg (not_lt.mpr ht.2), if_pos ((habs_le t).mpr ht)])
                (by rw [hf, if_neg hval_lo.1, if_pos hval_lo.2])
            have hmem : Set.Iic (1 - h) ∪ Set.Icc (1 - h) (1 + h) ∈ nhds (1 - h) :=
              Filter.mem_of_superset (isOpen_Iio.mem_nhds (show 1 - h < 1 + h by linarith))
                (fun t ht => if hle : t ≤ 1 - h then Or.inl hle else Or.inr ⟨le_of_not_ge hle, (Set.mem_Iio.mp ht).le⟩)
            exact (hwL.union hwR).hasDerivAt hmem
          · have hlt_lo : z < 1 - h := lt_of_le_of_ne (not_lt.mp hlo) heq_lo
            rw [if_neg hhi, if_neg (by rw [habs_le]; intro ⟨a, _⟩; linarith)]
            refine (hdL z).congr_of_eventuallyEq ?_
            filter_upwards [isOpen_Iio.mem_nhds hlt_lo] with t ht
            have ht' : t < 1 - h := Set.mem_Iio.mp ht
            rw [hf t, if_neg (by linarith : ¬ 1 + h < t),
              if_neg (by rw [habs_le]; intro ⟨a, _⟩; linarith)]
  have hmid_val_hi : p (1 + h) = 0 := by dsimp only [p]; field_simp [hh.ne']; ring
  have hmid_val_lo : p (1 - h) = 1 - (1 - h) := by dsimp only [p]; field_simp [hh.ne']; ring
  have hq_hi : q (1 + h) = 0 := by dsimp only [q]; field_simp [hh.ne']; ring
  have hq_lo : q (1 - h) = -1 := by dsimp only [q]; field_simp [hh.ne']; ring
  have hr_hi : r (1 + h) = 0 := by dsimp only [r]; field_simp [hh.ne']; ring
  have hr_lo : r (1 - h) = 0 := by dsimp only [r]; field_simp [hh.ne']; ring
  have hd1 : ∀ z, HasDerivAt (smoothHingeLoss h) (d1 z) z :=
    hpiece (smoothHingeLoss h) (fun t => 1 - t) p (fun _ => 0) (fun _ => -1) q (fun _ => 0)
      (fun _ => rfl)
      (fun z => ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).congr_deriv (by ring))
      hp_der (fun z => hasDerivAt_const z 0)
      hmid_val_lo hmid_val_hi hq_lo hq_hi
  have hd2 : ∀ z, HasDerivAt d1 (d2 z) z :=
    hpiece d1 (fun _ => -1) q (fun _ => 0) (fun _ => 0) r (fun _ => 0)
      (fun _ => rfl)
      (fun z => hasDerivAt_const z (-1))
      hq_der (fun z => hasDerivAt_const z 0)
      hq_lo hq_hi hr_lo hr_hi
  -- Careful fix for the 2 gluing blocks above: replace `exfalso` by shrinking neighborhood!
  have hd2_nn : ∀ z, 0 ≤ d2 z := by
    intro z
    dsimp only [d2]
    split_ifs with h1 h2
    · exact le_rfl
    · have hsq : (1 - z) ^ 2 ≤ h ^ 2 := by nlinarith [abs_nonneg (1 - z), sq_abs (1 - z)]
      have hpos : 0 < 4 * h ^ 3 := by positivity
      have heq : -3 * (1 - z) ^ 2 / (4 * h ^ 3) + 3 / (4 * h) =
          3 * (h ^ 2 - (1 - z) ^ 2) / (4 * h ^ 3) := by field_simp [hh.ne']; ring
      rw [heq]; exact div_nonneg (by linarith) hpos.le
    · exact le_rfl
  have hlip2 : ∀ z, |d2 z| ≤ 3 / (4 * h) := by
    intro z
    rw [abs_of_nonneg (hd2_nn z)]
    dsimp only [d2]
    split_ifs with h1 h2
    · positivity
    · have hneg : -3 * (1 - z) ^ 2 / (4 * h ^ 3) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (1 - z)]) (by positivity)
      linarith
    · positivity
  have hmono : Monotone d1 :=
    monotone_of_deriv_nonneg (fun z => (hd2 z).differentiableAt)
      (fun z => by rw [(hd2 z).deriv]; exact hd2_nn z)
  have hconv : ConvexOn ℝ Set.univ (smoothHingeLoss h) :=
    convexOn_of_monotone_deriv hd1 hmono
  have hlip1 : ∀ z, |d1 z| ≤ 1 := by
    intro z
    have hlo : -1 ≤ d1 z := by
      have := hmono (show min z (1 - h - 1) ≤ z from min_le_left _ _)
      have hval : d1 (min z (1 - h - 1)) = -1 := by
        have hlt : min z (1 - h - 1) < 1 - h := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        dsimp only [d1]
        rw [if_neg (by linarith), if_neg (by rw [habs_le]; intro ⟨a, _⟩; linarith)]
      rwa [hval] at this
    have hhi : d1 z ≤ 0 := by
      have := hmono (show z ≤ max z (1 + h + 1) from le_max_left _ _)
      have hval : d1 (max z (1 + h + 1)) = 0 := by
        have hgt : 1 + h < max z (1 + h + 1) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        simp [d1, hgt]
      rwa [hval] at this
    rw [abs_le]; exact ⟨hlo, by linarith⟩
  exact ⟨hconv, hd1, hd2, hlip1, hlip2⟩

theorem aux_prove_claim_7 : aux_claim_7 := by
  intro n d hn lam eps h hlam heps hh D D' hD hD' hadj
  dsimp only
  obtain ⟨hconv, hd1, hd2, hlip1, hlip2⟩ := smoothHingeLoss_props hh
  have hc3 := aux_prove_claim_3 n d hn lam eps hlam heps l2Reg id (smoothHingeLoss h) _
    hasGradientAt_l2Reg stronglyConvex_l2Reg hconv hd1 hlip1
  dsimp only at hc3
  have hc3d := hc3.2.2 D D' hD hD' hadj
  obtain ⟨f1, hf1, huniq1⟩ := hc3d.1
  obtain ⟨f2, hf2, huniq2⟩ := hc3d.2.1
  have hu1 : ∃! f, ∀ w, ermObj lam l2Reg (smoothHingeLoss h) D f ≤ ermObj lam l2Reg (smoothHingeLoss h) D w :=
    ⟨f1, hf1, huniq1⟩
  have hu2 : ∃! f, ∀ w, ermObj lam l2Reg (smoothHingeLoss h) D' f ≤ ermObj lam l2Reg (smoothHingeLoss h) D' w :=
    ⟨f2, hf2, huniq2⟩
  have he1 : ermSol lam l2Reg (smoothHingeLoss h) D = f1 := by
    dsimp only [ermSol]; rw [dif_pos hu1]
    exact huniq1 _ (Classical.choose_spec hu1).1
  have he2 : ermSol lam l2Reg (smoothHingeLoss h) D' = f2 := by
    dsimp only [ermSol]; rw [dif_pos hu2]
    exact huniq2 _ (Classical.choose_spec hu2).1
  have hout := hc3d.2.2 f1 f2 hf1 hf2
  have hdp1 : dpPairDef3 eps
      (outputPerturbMeasure d ((n : ℝ) * lam * eps / 2) f1)
      (outputPerturbMeasure d ((n : ℝ) * lam * eps / 2) f2) :=
    fun S hS => ⟨(hout.2.2.2 S hS).1, (hout.2.2.2 S hS).2.1⟩
  have hc4 := aux_prove_claim_4 n d hn lam eps (3 / (4 * h)) hlam heps (by positivity)
    l2Reg id (fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
    (smoothHingeLoss h) _ _ hasGradientAt_l2Reg hess_l2Reg stronglyConvex_l2Reg hconv hd1 hd2 hlip1 hlip2
  dsimp only at hc4
  have hc4d := hc4.2.2.2.2 D D' hD hD' hadj
  rw [he1, he2]
  exact ⟨hout.1, hout.2.1, hdp1, dpPairDef2_of_dpPairDef3 hdp1,
    hc4d.2.2.1, hc4d.2.2.2.1, hc4d.2.2.2.2.1, hc4d.2.2.2.2.2.1⟩

lemma huberLoss_props {h : ℝ} (hh : 0 < h) :
    let d1 (z : ℝ) : ℝ :=
      if 1 + h < z then 0
      else if |1 - z| ≤ h then -(1 + h - z) / (2 * h)
      else -1
    ConvexOn ℝ Set.univ (huberLoss h) ∧
    (∀ z, HasDerivAt (huberLoss h) (d1 z) z) ∧
    (∀ z, |d1 z| ≤ 1) ∧
    LipschitzWith (1 / (2 * h)).toNNReal d1 ∧
    (∀ z, z ≠ 1 - h → z ≠ 1 + h →
      ∃ dd : ℝ, 0 ≤ dd ∧ dd ≤ 1 / (2 * h) ∧ HasDerivAt d1 dd z) := by
  intro d1
  have habs_le : ∀ z, |1 - z| ≤ h ↔ 1 - h ≤ z ∧ z ≤ 1 + h := fun z => by
    rw [abs_le]; constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  let p (z : ℝ) : ℝ := (1 / (4 * h)) * (1 + h - z) ^ 2
  let q (z : ℝ) : ℝ := -(1 + h - z) / (2 * h)
  have hp_der : ∀ z, HasDerivAt p (q z) z := by
    intro z
    have h1 : HasDerivAt (fun t : ℝ => 1 + h - t) (-1) z :=
      ((hasDerivAt_const z (1 + h)).sub (hasDerivAt_id z)).congr_deriv (by ring)
    have h2 := (h1.pow 2).const_mul (1 / (4 * h))
    exact h2.congr_deriv (by dsimp only [q]; push_cast; field_simp [hh.ne']; ring)
  have hq_der : ∀ z, HasDerivAt q (1 / (2 * h)) z := by
    intro z
    have h1 : HasDerivAt (fun t : ℝ => -(1 + h - t)) 1 z :=
      (((hasDerivAt_const z (1 + h)).sub (hasDerivAt_id z)).neg).congr_deriv (by ring)
    exact (h1.div_const (2 * h)).congr_deriv (by ring)
  have hd1_eq_clamp : ∀ z, d1 z = max (-1) (min 0 (q z)) := by
    intro z
    dsimp only [d1, q]
    by_cases h1 : 1 + h < z
    · simp only [h1, ite_true]
      have hpos : 0 < -(1 + h - z) / (2 * h) := div_pos (by linarith) (by positivity)
      rw [min_eq_left hpos.le, max_eq_right (by norm_num)]
    · simp only [h1, ite_false]
      by_cases h2 : |1 - z| ≤ h
      · simp only [h2, ite_true]
        have ⟨hlo, hhi⟩ := (habs_le z).mp h2
        have hq0 : -(1 + h - z) / (2 * h) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        have hq1 : -1 ≤ -(1 + h - z) / (2 * h) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        rw [min_eq_right hq0, max_eq_right hq1]
      · simp only [h2, ite_false]
        have hlt : z < 1 - h := by
          by_contra hge; push_neg at hge
          exact h2 ((habs_le z).mpr ⟨hge, not_lt.mp h1⟩)
        have hq1 : -(1 + h - z) / (2 * h) ≤ -1 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        rw [min_eq_right (by linarith), max_eq_left hq1]
  have hd1 : ∀ z, HasDerivAt (huberLoss h) (d1 z) z := by
    intro z
    by_cases hhi : 1 + h < z
    · have hev : huberLoss h =ᶠ[nhds z] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hhi] with t ht
        dsimp only [huberLoss]; simp only [show 1 + h < t from ht, ite_true]
      have hdeq : d1 z = 0 := by dsimp only [d1]; rw [if_pos hhi]
      rw [hdeq]; exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases heq_hi : z = 1 + h
      · subst heq_hi
        have hval_hi : ¬ (1 + h < 1 + h) ∧ |1 - (1 + h)| ≤ h :=
          ⟨lt_irrefl _, by rw [habs_le]; constructor <;> linarith⟩
        have hqhi : q (1 + h) = 0 := by dsimp only [q]; ring
        have hdeq : d1 (1 + h) = 0 := by
          dsimp only [d1]; rw [if_neg hval_hi.1, if_pos hval_hi.2]; ring
        rw [hdeq]
        have hwL : HasDerivWithinAt (huberLoss h) 0 (Set.Icc (1 - h) (1 + h)) (1 + h) :=
          ((hp_der (1 + h)).congr_deriv hqhi).hasDerivWithinAt.congr
            (fun t ht => by dsimp only [huberLoss, p]; rw [if_neg (not_lt.mpr ht.2), if_pos ((habs_le t).mpr ht)])
            (by dsimp only [huberLoss, p]; rw [if_neg hval_hi.1, if_pos hval_hi.2])
        have hwR : HasDerivWithinAt (huberLoss h) 0 (Set.Ici (1 + h)) (1 + h) :=
          (hasDerivAt_const (1 + h) (0 : ℝ)).hasDerivWithinAt.congr
            (fun t ht => by
              by_cases ht_eq : t = 1 + h
              · subst ht_eq; dsimp only [huberLoss]; rw [if_neg hval_hi.1, if_pos hval_hi.2]; ring
              · dsimp only [huberLoss]; rw [if_pos (lt_of_le_of_ne ht (Ne.symm ht_eq))])
            (by dsimp only [huberLoss]; rw [if_neg hval_hi.1, if_pos hval_hi.2]; ring)
        have hmem : Set.Icc (1 - h) (1 + h) ∪ Set.Ici (1 + h) ∈ nhds (1 + h) :=
          Filter.mem_of_superset (isOpen_Ioi.mem_nhds (show 1 - h < 1 + h by linarith))
            (fun t ht => if hle : t ≤ 1 + h then Or.inl ⟨(Set.mem_Ioi.mp ht).le, hle⟩ else Or.inr (le_of_not_ge hle))
        exact (hwL.union hwR).hasDerivAt hmem
      · have hlt_hi : z < 1 + h := lt_of_le_of_ne (not_lt.mp hhi) heq_hi
        by_cases hlo : 1 - h < z
        · have hev : huberLoss h =ᶠ[nhds z] p := by
            filter_upwards [isOpen_Ioo.mem_nhds ⟨hlo, hlt_hi⟩] with t ht
            dsimp only [huberLoss, p]
            rw [if_neg (not_lt.mpr ht.2.le), if_pos ((habs_le t).mpr ⟨ht.1.le, ht.2.le⟩)]
          have hdeq : d1 z = q z := by
            dsimp only [d1, q]; rw [if_neg hhi, if_pos ((habs_le z).mpr ⟨hlo.le, hlt_hi.le⟩)]
          rw [hdeq]; exact (hp_der z).congr_of_eventuallyEq hev
        · by_cases heq_lo : z = 1 - h
          · subst heq_lo
            have hval_lo : ¬ (1 + h < 1 - h) ∧ |1 - (1 - h)| ≤ h :=
              ⟨by linarith, by rw [habs_le]; constructor <;> linarith⟩
            have hqlo : q (1 - h) = -1 := by dsimp only [q]; field_simp [hh.ne']; ring
            have hdeq : d1 (1 - h) = -1 := by
              dsimp only [d1]; rw [if_neg hval_lo.1, if_pos hval_lo.2]; field_simp [hh.ne']; ring
            rw [hdeq]
            have hsub_d : HasDerivAt (fun t : ℝ => 1 - t) (-1) (1 - h) :=
              ((hasDerivAt_const (1 - h) (1 : ℝ)).sub (hasDerivAt_id (1 - h))).congr_deriv (by ring)
            have hwL : HasDerivWithinAt (huberLoss h) (-1) (Set.Iic (1 - h)) (1 - h) :=
              hsub_d.hasDerivWithinAt.congr
                (fun t ht => by
                  by_cases ht_eq : t = 1 - h
                  · subst ht_eq; dsimp only [huberLoss]; rw [if_neg hval_lo.1, if_pos hval_lo.2]; field_simp [hh.ne']; ring
                  · have hlt_t : t < 1 - h := lt_of_le_of_ne ht ht_eq
                    dsimp only [huberLoss]
                    rw [if_neg (by linarith), if_neg (by rw [habs_le]; intro ⟨a, _⟩; linarith)])
                (by dsimp only [huberLoss]; rw [if_neg hval_lo.1, if_pos hval_lo.2]; field_simp [hh.ne']; ring)
            have hwR : HasDerivWithinAt (huberLoss h) (-1) (Set.Icc (1 - h) (1 + h)) (1 - h) :=
              ((hp_der (1 - h)).congr_deriv hqlo).hasDerivWithinAt.congr
                (fun t ht => by dsimp only [huberLoss, p]; rw [if_neg (not_lt.mpr ht.2), if_pos ((habs_le t).mpr ht)])
                (by dsimp only [huberLoss, p]; rw [if_neg hval_lo.1, if_pos hval_lo.2])
            have hmem : Set.Iic (1 - h) ∪ Set.Icc (1 - h) (1 + h) ∈ nhds (1 - h) :=
              Filter.mem_of_superset (isOpen_Iio.mem_nhds (show 1 - h < 1 + h by linarith))
                (fun t ht => if hle : t ≤ 1 - h then Or.inl hle else Or.inr ⟨le_of_not_ge hle, (Set.mem_Iio.mp ht).le⟩)
            exact (hwL.union hwR).hasDerivAt hmem
          · have hlt_lo : z < 1 - h := lt_of_le_of_ne (not_lt.mp hlo) heq_lo
            have hev : huberLoss h =ᶠ[nhds z] fun t => 1 - t := by
              filter_upwards [isOpen_Iio.mem_nhds hlt_lo] with t ht
              have ht' : t < 1 - h := Set.mem_Iio.mp ht
              dsimp only [huberLoss]
              rw [if_neg (by linarith), if_neg (by rw [habs_le]; intro ⟨a, _⟩; linarith)]
            have hdeq : d1 z = -1 := by
              dsimp only [d1]; rw [if_neg hhi, if_neg (by rw [habs_le]; intro ⟨a, _⟩; linarith)]
            rw [hdeq]
            exact (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).congr_deriv (by ring)).congr_of_eventuallyEq hev
  have hlip1 : ∀ z, |d1 z| ≤ 1 := fun z => by
    rw [hd1_eq_clamp, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) ((min_le_left _ _).trans (by norm_num))⟩
  have hmono : Monotone d1 := fun a b hab => by
    rw [hd1_eq_clamp a, hd1_eq_clamp b]
    have hq_le : q a ≤ q b := by
      dsimp only [q]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact max_le_max_left _ (min_le_min_left _ hq_le)
  have hconv : ConvexOn ℝ Set.univ (huberLoss h) :=
    convexOn_of_monotone_deriv hd1 hmono
  have hlip_d1 : LipschitzWith (1 / (2 * h)).toNNReal d1 := by
    intro a b
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hd1_eq_clamp a, hd1_eq_clamp b]
    have hclamp_lip : ∀ x y : ℝ, |max (-1) (min 0 x) - max (-1) (min 0 y)| ≤ |x - y| := by
      intro x y
      have h1 : |min 0 x - min 0 y| ≤ |x - y| := by
        rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
        · simp [min_eq_right hx, min_eq_right hy]
        · rw [min_eq_right hx, min_eq_left hy, abs_le]
          exact ⟨by linarith [neg_abs_le (x - y), hy], by linarith [abs_nonneg (x - y), hx]⟩
        · rw [min_eq_left hx, min_eq_right hy, abs_le]
          exact ⟨by linarith [neg_abs_le (x - y), abs_nonneg (x - y), hy], by linarith [le_abs_self (x - y), hx]⟩
        · simp [min_eq_left hx, min_eq_left hy]
      have h2 : ∀ u v : ℝ, |max (-1) u - max (-1) v| ≤ |u - v| := by
        intro u v
        rcases le_total (-1) u with hu | hu <;> rcases le_total (-1) v with hv | hv
        · simp [max_eq_right hu, max_eq_right hv]
        · rw [max_eq_right hu, max_eq_left hv, abs_le]
          exact ⟨by linarith [neg_abs_le (u - v), abs_nonneg (u - v), hu], by linarith [le_abs_self (u - v), hv]⟩
        · rw [max_eq_left hu, max_eq_right hv, abs_le]
          exact ⟨by linarith [neg_abs_le (u - v), hv], by linarith [abs_nonneg (u - v), hu]⟩
        · simp [max_eq_left hu, max_eq_left hv]
      exact (h2 _ _).trans h1
    have hq_diff : |q a - q b| = 1 / (2 * h) * |a - b| := by
      have : q a - q b = (a - b) / (2 * h) := by dsimp only [q]; ring
      rw [this, abs_div, abs_of_pos (by positivity : 0 < 2 * h)]; ring
    exact (hclamp_lip (q a) (q b)).trans (le_of_eq hq_diff)
  have hdd_off : ∀ z, z ≠ 1 - h → z ≠ 1 + h →
      ∃ dd : ℝ, 0 ≤ dd ∧ dd ≤ 1 / (2 * h) ∧ HasDerivAt d1 dd z := by
    intro z hne1 hne2
    by_cases hhi : 1 + h < z
    · have hev : d1 =ᶠ[nhds z] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hhi] with t ht
        dsimp only [d1]; simp only [show 1 + h < t from ht, ite_true]
      exact ⟨0, le_rfl, by positivity, (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev⟩
    · have hlt_hi : z < 1 + h := lt_of_le_of_ne (not_lt.mp hhi) hne2
      by_cases hlo : 1 - h < z
      · have hev : d1 =ᶠ[nhds z] q := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hlo, hlt_hi⟩] with t ht
          simp [d1, not_lt.mpr ht.2.le, (habs_le t).mpr ⟨ht.1.le, ht.2.le⟩, q]
        exact ⟨1 / (2 * h), by positivity, le_rfl, (hq_der z).congr_of_eventuallyEq hev⟩
      · have hlt_lo : z < 1 - h := lt_of_le_of_ne (not_lt.mp hlo) hne1
        have hev : d1 =ᶠ[nhds z] fun _ => (-1 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hlt_lo] with t ht
          have ht' : t < 1 - h := Set.mem_Iio.mp ht
          dsimp only [d1]; rw [if_neg (by linarith), if_neg (by rw [habs_le]; intro ⟨a, _⟩; linarith)]
        exact ⟨0, le_rfl, by positivity, (hasDerivAt_const z (-1 : ℝ)).congr_of_eventuallyEq hev⟩
  exact ⟨hconv, hd1, hlip1, hlip_d1, hdd_off⟩

-- Piecewise-affine image of a proper affine hyperplane has Lebesgue measure zero!
lemma huber_map_hyperplane_null {n d : ℕ} (lam delta h : ℝ)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (hu : u ≠ 0) (t : ℝ) :
    let d1 (z : ℝ) : ℝ :=
      if 1 + h < z then 0
      else if |1 - z| ≤ h then -(1 + h - z) / (2 * h)
      else -1
    let G := objPerturbMap lam delta id d1 D
    let H : Set (EuclideanSpace ℝ (Fin d)) := {f | inner ℝ f u = t}
    MeasureTheory.volume (G '' H) = 0 := by
  intro d1 G H
  -- Classify each sample i into region 0 (z > 1+h), 1 (|1-z| <= h), or 2 (z < 1-h)
  let region (z : ℝ) : Fin 3 :=
    if 1 + h < z then 0 else if |1 - z| ≤ h then 1 else 2
  let piece (s : Fin n → Fin 3) : Set (EuclideanSpace ℝ (Fin d)) :=
    {f | f ∈ H ∧ ∀ i : Fin n, region ((D i).2 * inner ℝ f (D i).1) = s i}
  have hcov : H ⊆ ⋃ s : Fin n → Fin 3, piece s := by
    intro f hf
    exact Set.mem_iUnion.mpr ⟨fun i => region ((D i).2 * inner ℝ f (D i).1), hf, fun _ => rfl⟩
  have hsub : G '' H ⊆ ⋃ s : Fin n → Fin 3, G '' piece s := by
    rw [← Set.image_iUnion]; exact Set.image_mono hcov
  refine MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_iUnion_null fun s => ?_)
  -- On piece s, G agrees with an affine map L_s f + c_s!
  let Ls : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun f =>
        -((n : ℝ) * (lam + delta)) • f -
        ∑ i : Fin n,
          if s i = 1 then (((D i).2 ^ 2 / (2 * h)) * inner ℝ f (D i).1) • (D i).1 else 0
      map_add' := fun f g => by
        have hsum_add :
            ∑ i : Fin n, (if s i = 1 then (((D i).2 ^ 2 / (2 * h)) * inner ℝ (f + g) (D i).1) • (D i).1 else 0) =
            (∑ i : Fin n, if s i = 1 then (((D i).2 ^ 2 / (2 * h)) * inner ℝ f (D i).1) • (D i).1 else 0) +
            (∑ i : Fin n, if s i = 1 then (((D i).2 ^ 2 / (2 * h)) * inner ℝ g (D i).1) • (D i).1 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs
          · rw [inner_add_left, mul_add, add_smul]
          · simp
        rw [hsum_add, smul_add]; abel
      map_smul' := fun r f => by
        simp only [RingHom.id_apply, smul_sub, smul_neg, Finset.smul_sum, inner_smul_left,
          conj_trivial, smul_smul]
        congr 1
        · congr 1; ring
        · refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hsi : s i = 1
          · simp only [hsi, ite_true, smul_smul]; congr 1; ring
          · simp [hsi] }
  let cs : EuclideanSpace ℝ (Fin d) :=
    -∑ i : Fin n,
      if s i = 1 then (-(D i).2 * (1 + h) / (2 * h)) • (D i).1
      else if s i = 2 then (-(D i).2) • (D i).1
      else 0
  have hG_eq_aff : ∀ f ∈ piece s, G f = Ls f + cs := by
    intro f hf
    dsimp only [G, objPerturbMap, Ls, cs, id]
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hsum :
        ∑ i : Fin n, ((D i).2 * d1 ((D i).2 * inner ℝ f (D i).1)) • (D i).1 =
        (∑ i : Fin n, if s i = 1 then (((D i).2 ^ 2 / (2 * h)) * inner ℝ f (D i).1) • (D i).1 else 0) +
        (∑ i : Fin n, if s i = 1 then (-(D i).2 * (1 + h) / (2 * h)) • (D i).1
                      else if s i = 2 then (-(D i).2) • (D i).1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs := hf.2 i
      dsimp only [region] at hs
      dsimp only [d1]
      by_cases h1 : 1 + h < (D i).2 * inner ℝ f (D i).1
      · simp only [h1, ite_true] at hs ⊢; rw [← hs]; simp
      · by_cases h2 : |1 - (D i).2 * inner ℝ f (D i).1| ≤ h
        · simp only [h1, h2, ite_false, ite_true] at hs ⊢
          rw [← hs]; simp only [ite_true, ← add_smul]
          congr 1; ring
        · simp only [h1, h2, ite_false] at hs ⊢
          rw [← hs]; simp
    rw [hsum]
    ext j; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  -- Show the affine subspace spanned by H mapped through (fun f => Ls f + cs) is proper!
  have hne_top : ∀ (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
      A ≠ ⊤ → MeasureTheory.volume (A : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    fun A hA => MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume A hA
  let kerU : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.ker (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u).toLinearMap
  have hkerU_lt : Module.finrank ℝ kerU < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u).toLinearMap
    have hpos : 0 < Module.finrank ℝ
        (LinearMap.range (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u).toLinearMap) := by
      have hne : LinearMap.range (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u).toLinearMap ≠ ⊥ := by
        intro hbot
        have hmem : inner ℝ u u ∈ (⊥ : Submodule ℝ ℝ) := by
          rw [← hbot]
          exact ⟨u, by simp [InnerProductSpace.toDual_apply_apply]⟩
        have h0 : inner ℝ u u = 0 := hmem
        exact hu (inner_self_eq_zero.mp h0)
      exact Module.finrank_pos_iff_exists_ne_zero.mpr (by
        obtain ⟨x, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        exact ⟨⟨x, hx.1⟩, fun h0 => hx.2 (congrArg Subtype.val h0)⟩)
    have hfin : Module.finrank ℝ (LinearMap.range (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u).toLinearMap) +
        Module.finrank ℝ kerU = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := hrn
    omega
  by_cases hne : (piece s).Nonempty
  · obtain ⟨f0, hf0⟩ := hne
    let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
      AffineSubspace.mk' (Ls f0 + cs) (kerU.map Ls)
    have hsubA : G '' piece s ⊆ (A : Set (EuclideanSpace ℝ (Fin d))) := by
      rintro _ ⟨f, hf, rfl⟩
      rw [hG_eq_aff f hf]
      change Ls f + cs ∈ AffineSubspace.mk' (Ls f0 + cs) (kerU.map Ls)
      rw [AffineSubspace.mem_mk']
      have hdiff_eq : (Ls f + cs) -ᵥ (Ls f0 + cs) = Ls (f - f0) := by
        simp [vsub_eq_sub, map_sub]
      rw [hdiff_eq]
      refine ⟨f - f0, ?_, rfl⟩
      change inner ℝ u (f - f0) = 0
      rw [real_inner_comm, inner_sub_left, hf.1, hf0.1, sub_self]
    have hA_ne_top : A ≠ ⊤ := by
      intro htop
      have hdir : A.direction = ⊤ := by rw [htop, AffineSubspace.direction_top]
      have hdir_eq : A.direction = kerU.map Ls := AffineSubspace.direction_mk' _ _
      rw [hdir_eq] at hdir
      have hle : Module.finrank ℝ (kerU.map Ls) ≤ Module.finrank ℝ kerU :=
        Submodule.finrank_map_le Ls kerU
      rw [hdir, finrank_top] at hle
      omega
    exact MeasureTheory.measure_mono_null hsubA (hne_top A hA_ne_top)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, MeasureTheory.measure_empty]

theorem aux_prove_claim_8 : aux_claim_8 := by
  intro n d hn lam eps h hlam heps hh D D' hD hD' hadj
  dsimp only
  obtain ⟨hconv, hd1, hlip1, _, hdd_off⟩ := huberLoss_props hh
  let d1 (z : ℝ) : ℝ :=
    if 1 + h < z then 0
    else if |1 - z| ≤ h then -(1 + h - z) / (2 * h)
    else -1
  let c : ℝ := 1 / (2 * h)
  let delta : ℝ := objPerturbDelta n lam eps c
  -- Bad set: hyperplanes where y_i * <f, x_i> in {1-h, 1+h} and y_i • x_i ≠ 0
  let pts : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.univ.image (fun i : Fin n => (D i).2 • (D i).1)) ∪
    (Finset.univ.image (fun i : Fin n => (D' i).2 • (D' i).1))
  let bad : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋃ u ∈ pts.filter (fun u => u ≠ 0),
      {f | inner ℝ f u = 1 - h} ∪ {f | inner ℝ f u = 1 + h}
  have hbad_meas : MeasurableSet bad := by
    refine Finset.measurableSet_biUnion _ fun u _ => ?_
    exact (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet.union
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hhyp_null : ∀ (u : EuclideanSpace ℝ (Fin d)) (t : ℝ), u ≠ 0 →
      MeasureTheory.volume {f : EuclideanSpace ℝ (Fin d) | inner ℝ f u = t} = 0 := by
    intro u t hu
    by_cases hne : {f : EuclideanSpace ℝ (Fin d) | inner ℝ f u = t}.Nonempty
    · obtain ⟨f0, hf0⟩ := hne
      let kerU : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
        LinearMap.ker (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u).toLinearMap
      let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' f0 kerU
      have heq : {f : EuclideanSpace ℝ (Fin d) | inner ℝ f u = t} = (A : Set _) := by
        ext f; simp only [Set.mem_setOf_eq, AffineSubspace.mem_mk', vsub_eq_sub, SetLike.mem_coe]
        change inner ℝ f u = t ↔ inner ℝ u (f - f0) = 0
        rw [inner_sub_right, real_inner_comm f u, real_inner_comm f0 u, hf0]; constructor <;> intro h <;> linarith
      rw [heq]
      refine MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume A fun htop => ?_
      have hdir : kerU = ⊤ := by
        have := congrArg AffineSubspace.direction htop
        simpa [A, AffineSubspace.direction_mk', AffineSubspace.direction_top] using this
      have hmem : u ∈ kerU := by rw [hdir]; trivial
      have h0 : inner ℝ u u = 0 := hmem
      exact hu (inner_self_eq_zero.mp h0)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, MeasureTheory.measure_empty]
  have hbad_null : MeasureTheory.volume bad = 0 := by
    refine MeasureTheory.measure_biUnion_null_iff (pts.filter (fun u => u ≠ 0)).countable_toSet |>.mpr ?_
    intro u hu
    have hne : u ≠ 0 := (Finset.mem_filter.mp hu).2
    exact MeasureTheory.measure_union_null (hhyp_null u (1 - h) hne) (hhyp_null u (1 + h) hne)
  have hmap_null : ∀ (E : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
      MeasureTheory.volume (objPerturbMap lam delta id d1 E '' bad) = 0 := by
    intro E
    dsimp only [bad]
    rw [Set.image_iUnion₂]
    refine (MeasureTheory.measure_biUnion_null_iff (pts.filter (fun u => u ≠ 0)).countable_toSet).mpr ?_
    intro u hu
    have hne : u ≠ 0 := (Finset.mem_filter.mp hu).2
    rw [Set.image_union]
    exact MeasureTheory.measure_union_null
      (huber_map_hyperplane_null lam delta h E u hne (1 - h))
      (huber_map_hyperplane_null lam delta h E u hne (1 + h))
  have hdd_on : ∀ f ∉ bad, ∃ dd : Fin n → ℝ, ∃ dd' : Fin n → ℝ,
      (∀ i : Fin n, 0 ≤ dd i ∧ dd i ≤ c ∧
        ((D i).2 • (D i).1 = 0 ∧ dd i = 0 ∨
          HasDerivAt d1 (dd i) ((D i).2 * inner ℝ f (D i).1))) ∧
      (∀ i : Fin n, 0 ≤ dd' i ∧ dd' i ≤ c ∧
        ((D' i).2 • (D' i).1 = 0 ∧ dd' i = 0 ∨
          HasDerivAt d1 (dd' i) ((D' i).2 * inner ℝ f (D' i).1))) := by
    intro f hf
    have hsample : ∀ (p : EuclideanSpace ℝ (Fin d) × ℝ), p.2 • p.1 ∈ pts →
        ∃ dd : ℝ, 0 ≤ dd ∧ dd ≤ c ∧
          ((p.2 • p.1 = 0 ∧ dd = 0) ∨ HasDerivAt d1 dd (p.2 * inner ℝ f p.1)) := by
      intro p hp
      by_cases hu : p.2 • p.1 = 0
      · exact ⟨0, le_rfl, by positivity, Or.inl ⟨hu, rfl⟩⟩
      · have hne_mem : ¬ (inner ℝ f (p.2 • p.1) = 1 - h ∨ inner ℝ f (p.2 • p.1) = 1 + h) := by
          intro hor; exact hf (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hp, hu⟩) hor)
        rw [inner_smul_right] at hne_mem
        push_neg at hne_mem
        obtain ⟨dd, h0, hc', hder⟩ := hdd_off _ hne_mem.1 hne_mem.2
        exact ⟨dd, h0, hc', Or.inr hder⟩
    have hD_ex : ∀ i : Fin n, ∃ dd : ℝ, 0 ≤ dd ∧ dd ≤ c ∧
        ((D i).2 • (D i).1 = 0 ∧ dd = 0 ∨
          HasDerivAt d1 dd ((D i).2 * inner ℝ f (D i).1)) :=
      fun i => hsample (D i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hD'_ex : ∀ i : Fin n, ∃ dd : ℝ, 0 ≤ dd ∧ dd ≤ c ∧
        ((D' i).2 • (D' i).1 = 0 ∧ dd = 0 ∨
          HasDerivAt d1 dd ((D' i).2 * inner ℝ f (D' i).1)) :=
      fun i => hsample (D' i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    exact ⟨fun i => (hD_ex i).choose, fun i => (hD'_ex i).choose,
      fun i => (hD_ex i).choose_spec, fun i => (hD'_ex i).choose_spec⟩
  have hm := objectivePerturb_dp_master hn hlam heps (by positivity : 0 ≤ c)
    hasGradientAt_l2Reg hess_l2Reg stronglyConvex_l2Reg hconv hd1 hlip1 hD hD' hadj
    bad hbad_meas hbad_null (hmap_null D) (hmap_null D') hdd_on
  exact ⟨hm.1, hm.2.1, hm.2.2.1⟩

-- ============================================================================
-- Section F: Block 7 - Parameter Tuning (aux_claim_17, aux_claim_18)
-- ============================================================================

lemma tuneWeight_pos {m : ℕ} (hm : 0 < m) (eps : ℝ) (z : Fin m → ℝ) (i : Fin m) :
    0 < tuneWeight eps z i := by
  dsimp only [tuneWeight]
  exact div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩)

lemma tuneWeight_sum_one {m : ℕ} (hm : 0 < m) (eps : ℝ) (z : Fin m → ℝ) :
    ∑ i : Fin m, tuneWeight eps z i = 1 := by
  dsimp only [tuneWeight]
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩).ne'

-- === MODULE: M05_Base.lean ===
lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → MeasureTheory.Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, MeasureTheory.Measure.add_apply, ih, Finset.sum_insert ha]

lemma tuneMeasure_univ {m : ℕ} (hm : 0 < m) (eps : ℝ) (z : Fin m → ℝ) :
    tuneMeasure eps z Set.univ = 1 := by
  dsimp only [tuneMeasure]
  rw [measure_finset_sum_apply]
  simp only [MeasureTheory.Measure.smul_apply,
    MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (tuneWeight_pos hm eps z i).le),
    tuneWeight_sum_one hm eps z, ENNReal.ofReal_one]

lemma tuneWeight_dp {m : ℕ} (hm : 0 < m) {eps : ℝ} (heps : 0 < eps)
    {z z' : Fin m → ℝ} (hdiff : ∀ i : Fin m, |z i - z' i| ≤ 1) (i : Fin m) :
    Real.exp (-eps) * tuneWeight eps z' i ≤ tuneWeight eps z i ∧
    tuneWeight eps z i ≤ Real.exp eps * tuneWeight eps z' i := by
  have hterm : ∀ j : Fin m,
      Real.exp (-eps / 2) * Real.exp (-eps * z' j / 2) ≤ Real.exp (-eps * z j / 2) ∧
      Real.exp (-eps * z j / 2) ≤ Real.exp (eps / 2) * Real.exp (-eps * z' j / 2) := by
    intro j
    have ⟨hlo, hhi⟩ := abs_le.mp (hdiff j)
    rw [← Real.exp_add, ← Real.exp_add]
    exact ⟨Real.exp_le_exp.mpr (by nlinarith), Real.exp_le_exp.mpr (by nlinarith)⟩
  set S := ∑ j : Fin m, Real.exp (-eps * z j / 2)
  set S' := ∑ j : Fin m, Real.exp (-eps * z' j / 2)
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hS'_pos : 0 < S' := Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hS_lo : Real.exp (-eps / 2) * S' ≤ S := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (hterm j).1
  have hS_hi : S ≤ Real.exp (eps / 2) * S' := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (hterm j).2
  dsimp only [tuneWeight]
  refine ⟨?_, ?_⟩
  · rw [show Real.exp (-eps) * (Real.exp (-eps * z' i / 2) / S') =
        (Real.exp (-eps) * Real.exp (-eps * z' i / 2)) / S' by ring,
      div_le_div_iff₀ hS'_pos hS_pos]
    calc Real.exp (-eps) * Real.exp (-eps * z' i / 2) * S
        ≤ Real.exp (-eps) * Real.exp (-eps * z' i / 2) * (Real.exp (eps / 2) * S') :=
          mul_le_mul_of_nonneg_left hS_hi (by positivity)
      _ = (Real.exp (-eps / 2) * Real.exp (-eps * z' i / 2)) * S' := by
          have : Real.exp (-eps) * Real.exp (eps / 2) = Real.exp (-eps / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination Real.exp (-eps * z' i / 2) * S' * this
      _ ≤ Real.exp (-eps * z i / 2) * S' :=
          mul_le_mul_of_nonneg_right (hterm i).1 hS'_pos.le
  · rw [show Real.exp eps * (Real.exp (-eps * z' i / 2) / S') =
        (Real.exp eps * Real.exp (-eps * z' i / 2)) / S' by ring,
      div_le_div_iff₀ hS_pos hS'_pos]
    calc Real.exp (-eps * z i / 2) * S'
        ≤ (Real.exp (eps / 2) * Real.exp (-eps * z' i / 2)) * S' :=
          mul_le_mul_of_nonneg_right (hterm i).2 hS'_pos.le
      _ = (Real.exp eps * Real.exp (-eps * z' i / 2)) * (Real.exp (-eps / 2) * S') := by
          have : Real.exp eps * Real.exp (-eps / 2) = Real.exp (eps / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination Real.exp (-eps * z' i / 2) * S' * this.symm
      _ ≤ Real.exp eps * Real.exp (-eps * z' i / 2) * S :=
          mul_le_mul_of_nonneg_left hS_lo (by positivity)

theorem aux_prove_claim_17 : aux_claim_17 := by
  intro m s hm hs eps heps F X Y _ _ learners pred hprob hmeas hdp blocks blocks' val val' hadj
  dsimp only
  haveI : ∀ j B, MeasureTheory.IsProbabilityMeasure (learners j B) := hprob
  have hkernel_meas : ∀ (v : Fin s → X × Y),
      Measurable (fun fs : Fin m → F =>
        (tuneMeasure eps (fun i : Fin m => (mistakeCount pred (fs i) v : ℝ))).map
          (fun i => (fs, i))) := by
    intro v
    have htw_meas : ∀ i : Fin m, Measurable (fun fs : Fin m → F =>
        ENNReal.ofReal (tuneWeight eps (fun j : Fin m => (mistakeCount pred (fs j) v : ℝ)) i)) := by
      intro i
      have hmc : ∀ j : Fin m, Measurable (fun fs : Fin m → F => (mistakeCount pred (fs j) v : ℝ)) :=
        fun j => (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp ((hmeas v).comp (measurable_pi_apply j))
      dsimp only [tuneWeight]
      refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
      · exact Real.continuous_exp.measurable.comp (((hmc i).const_mul (-eps)).div_const 2)
      · exact Finset.measurable_sum Finset.univ fun j _ =>
          Real.continuous_exp.measurable.comp (((hmc j).const_mul (-eps)).div_const 2)
    refine MeasureTheory.Measure.measurable_of_measurable_coe _ fun E hE => ?_
    have heq : (fun fs : Fin m → F =>
        ((tuneMeasure eps (fun i : Fin m => (mistakeCount pred (fs i) v : ℝ))).map
          (fun i => (fs, i))) E) =
      fun fs : Fin m → F =>
        ∑ i : Fin m, ENNReal.ofReal (tuneWeight eps (fun j : Fin m => (mistakeCount pred (fs j) v : ℝ)) i) *
          E.indicator (fun _ => (1 : ENNReal)) (fs, i) := by
      ext fs
      rw [MeasureTheory.Measure.map_apply (f := fun i : Fin m => (fs, i))
        (measurable_const.prodMk measurable_id) hE]
      dsimp only [tuneMeasure]
      rw [measure_finset_sum_apply]
      simp only [MeasureTheory.Measure.smul_apply,
        MeasureTheory.Measure.dirac_apply' _ (measurable_const.prodMk measurable_id hE),
        Set.indicator_apply, Set.mem_preimage, Pi.one_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by by_cases hi : (fs, i) ∈ E <;> simp [hi]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    refine (htw_meas i).mul ?_
    exact (measurable_const.indicator hE).comp (measurable_id.prodMk measurable_const)
  have hjoint_eq : ∀ (bs : Fin m → Fin s → X × Y) (v : Fin s → X × Y)
      (E : Set ((Fin m → F) × Fin m)), MeasurableSet E →
      tuneJointMeasure eps learners pred bs v E =
        ∫⁻ fs, ∑ i : Fin m,
          ENNReal.ofReal (tuneWeight eps (fun j : Fin m => (mistakeCount pred (fs j) v : ℝ)) i) *
            E.indicator (fun _ => (1 : ENNReal)) (fs, i)
          ∂(MeasureTheory.Measure.pi (fun j : Fin m => learners j (bs j))) := by
    intro bs v E hE
    dsimp only [tuneJointMeasure]
    rw [MeasureTheory.Measure.bind_apply hE (hkernel_meas v).aemeasurable]
    refine MeasureTheory.lintegral_congr fun fs => ?_
    rw [MeasureTheory.Measure.map_apply (f := fun i : Fin m => (fs, i))
      (measurable_const.prodMk measurable_id) hE]
    dsimp only [tuneMeasure]
    rw [measure_finset_sum_apply]
    simp only [MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.dirac_apply' _ (measurable_const.prodMk measurable_id hE),
      Set.indicator_apply, Set.mem_preimage, Pi.one_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : (fs, i) ∈ E <;> simp [hi]
  have hjoint_univ : ∀ (bs : Fin m → Fin s → X × Y) (v : Fin s → X × Y),
      tuneJointMeasure eps learners pred bs v Set.univ = 1 := by
    intro bs v
    rw [hjoint_eq bs v Set.univ MeasurableSet.univ]
    have h1 : ∀ fs : Fin m → F,
        ∑ i : Fin m, ENNReal.ofReal (tuneWeight eps (fun j => (mistakeCount pred (fs j) v : ℝ)) i) *
          (Set.univ : Set ((Fin m → F) × Fin m)).indicator (fun _ => (1 : ENNReal)) (fs, i) = 1 := by
      intro fs
      simp only [Set.indicator_univ, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (tuneWeight_pos hm eps _ i).le),
        tuneWeight_sum_one hm eps _, ENNReal.ofReal_one]
    simp_rw [h1, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
  have hdp_joint : dpPairDef3 eps
      (tuneJointMeasure eps learners pred blocks val)
      (tuneJointMeasure eps learners pred blocks' val') := by
    intro E hE
    rw [hjoint_eq blocks val E hE, hjoint_eq blocks' val' E hE]
    rcases hadj with ⟨hblk, r, hr⟩ | ⟨hval, k, hblk, hbk⟩
    · -- Case 1: entry changed in validation block val
      have hpi_eq : MeasureTheory.Measure.pi (fun j : Fin m => learners j (blocks' j)) =
          MeasureTheory.Measure.pi (fun j : Fin m => learners j (blocks j)) := by
        congr 1; ext j; rw [hblk j]
      rw [hpi_eq]
      have hmc_diff : ∀ (f : F),
          |(mistakeCount pred f val : ℝ) - (mistakeCount pred f val' : ℝ)| ≤ 1 := by
        intro f
        have hstep : ∀ (B1 B2 : Fin s → X × Y), (∀ t ≠ r, B2 t = B1 t) →
            mistakeCount pred f B1 ≤ mistakeCount pred f B2 + 1 := by
          intro B1 B2 heq
          dsimp only [mistakeCount]
          have hsub : Finset.univ.filter (fun t => pred f (B1 t).1 ≠ (B1 t).2) ⊆
              insert r (Finset.univ.filter (fun t => pred f (B2 t).1 ≠ (B2 t).2)) := by
            intro t ht
            by_cases htr : t = r
            · exact Finset.mem_insert.mpr (Or.inl htr)
            · refine Finset.mem_insert.mpr (Or.inr ?_)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
              rwa [heq t htr]
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have h1 : (mistakeCount pred f val : ℝ) ≤ (mistakeCount pred f val' : ℝ) + 1 := by
          exact_mod_cast hstep val val' hr
        have h2 : (mistakeCount pred f val' : ℝ) ≤ (mistakeCount pred f val : ℝ) + 1 := by
          exact_mod_cast hstep val' val (fun t ht => (hr t ht).symm)
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      have hpw_lo : ∀ fs : Fin m → F,
          ENNReal.ofReal (Real.exp (-eps)) *
            ∑ i : Fin m, ENNReal.ofReal (tuneWeight eps (fun j => (mistakeCount pred (fs j) val' : ℝ)) i) *
              E.indicator (fun _ => (1 : ENNReal)) (fs, i) ≤
          ∑ i : Fin m, ENNReal.ofReal (tuneWeight eps (fun j => (mistakeCount pred (fs j) val : ℝ)) i) *
            E.indicator (fun _ => (1 : ENNReal)) (fs, i) := by
        intro fs
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
          (tuneWeight_dp hm heps (fun j => hmc_diff (fs j)) i).1) bot_le
      have hpw_hi : ∀ fs : Fin m → F,
          ∑ i : Fin m, ENNReal.ofReal (tuneWeight eps (fun j => (mistakeCount pred (fs j) val : ℝ)) i) *
            E.indicator (fun _ => (1 : ENNReal)) (fs, i) ≤
          ENNReal.ofReal (Real.exp eps) *
            ∑ i : Fin m, ENNReal.ofReal (tuneWeight eps (fun j => (mistakeCount pred (fs j) val' : ℝ)) i) *
              E.indicator (fun _ => (1 : ENNReal)) (fs, i) := by
        intro fs
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
          (tuneWeight_dp hm heps (fun j => hmc_diff (fs j)) i).2) bot_le
      rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ⟨MeasureTheory.lintegral_mono hpw_lo, MeasureTheory.lintegral_mono hpw_hi⟩
    · -- Case 2: entry changed in training block k
      rw [hval]
      cases m with
      | zero => exact (Nat.not_lt_zero 0 hm).elim
      | succ m' =>
        let g : (Fin (m' + 1) → F) → ENNReal := fun fs =>
          ∑ i : Fin (m' + 1),
            ENNReal.ofReal (tuneWeight eps (fun j => (mistakeCount pred (fs j) val : ℝ)) i) *
              E.indicator (fun _ => (1 : ENNReal)) (fs, i)
        have hg_meas : Measurable g := by
          refine Finset.measurable_sum Finset.univ fun i _ => ?_
          have hmc : ∀ j, Measurable (fun fs : Fin (m' + 1) → F => (mistakeCount pred (fs j) val : ℝ)) :=
            fun j => (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp ((hmeas val).comp (measurable_pi_apply j))
          refine (ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)).mul
            ((measurable_const.indicator hE).comp (measurable_id.prodMk measurable_const))
          · exact Real.continuous_exp.measurable.comp (((hmc i).const_mul (-eps)).div_const 2)
          · exact Finset.measurable_sum Finset.univ fun j _ =>
              Real.continuous_exp.measurable.comp (((hmc j).const_mul (-eps)).div_const 2)
        have hsplit_int : ∀ (bs : Fin (m' + 1) → Fin s → X × Y),
            ∫⁻ fs, g fs ∂(MeasureTheory.Measure.pi (fun j => learners j (bs j))) =
              ∫⁻ rest, ∫⁻ fk, g (k.insertNth fk rest) ∂(learners k (bs k))
                ∂(MeasureTheory.Measure.pi (fun j : Fin m' => learners (k.succAbove j) (bs (k.succAbove j)))) := by
          intro bs
          have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
            (fun j : Fin (m' + 1) => learners j (bs j)) k
          have h1 := hmp.symm.lintegral_comp_emb
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => F) k).symm.measurableEmbedding g
          rw [← h1, MeasureTheory.lintegral_prod_symm]
          · rfl
          · exact (hg_meas.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => F) k).symm.measurable).aemeasurable
        rw [hsplit_int blocks, hsplit_int blocks']
        have hrest_eq : MeasureTheory.Measure.pi (fun j : Fin m' => learners (k.succAbove j) (blocks' (k.succAbove j))) =
            MeasureTheory.Measure.pi (fun j : Fin m' => learners (k.succAbove j) (blocks (k.succAbove j))) := by
          congr 1; ext j; rw [hblk (k.succAbove j) (Fin.succAbove_ne k j)]
        rw [hrest_eq]
        have hdp_k := (hdp k (blocks k) (blocks' k) hbk).1
        have hinner : ∀ (rest : Fin m' → F),
            ENNReal.ofReal (Real.exp (-eps)) *
              ∫⁻ fk, g (k.insertNth fk rest) ∂(learners k (blocks' k)) ≤
              ∫⁻ fk, g (k.insertNth fk rest) ∂(learners k (blocks k)) ∧
            ∫⁻ fk, g (k.insertNth fk rest) ∂(learners k (blocks k)) ≤
              ENNReal.ofReal (Real.exp eps) *
                ∫⁻ fk, g (k.insertNth fk rest) ∂(learners k (blocks' k)) := by
          intro rest
          let h : F → ENNReal := fun fk => g (k.insertNth fk rest)
          have hh_meas : Measurable h :=
            hg_meas.comp ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => F) k).symm.measurable.comp
              (measurable_id.prodMk measurable_const))
          have hle_meas : ∀ (c : ℝ) (μ ν : MeasureTheory.Measure F),
              (∀ T, MeasurableSet T → μ T ≤ ENNReal.ofReal c * ν T) →
              ∫⁻ x, h x ∂μ ≤ ENNReal.ofReal c * ∫⁻ x, h x ∂ν := by
            intro c μ ν hle
            have hle_m : μ ≤ ENNReal.ofReal c • ν := by
              intro T
              by_cases hT : MeasurableSet T
              · simpa [MeasureTheory.Measure.smul_apply, smul_eq_mul] using hle T hT
              · obtain ⟨S, hTS, hS, hSe⟩ := MeasureTheory.exists_measurable_superset ν T
                calc μ T ≤ μ S := MeasureTheory.measure_mono hTS
                  _ ≤ ENNReal.ofReal c * ν S := hle S hS
                  _ = ENNReal.ofReal c * ν T := by rw [hSe]
            calc ∫⁻ x, h x ∂μ ≤ ∫⁻ x, h x ∂(ENNReal.ofReal c • ν) :=
                  MeasureTheory.lintegral_mono' hle_m le_rfl
              _ = ENNReal.ofReal c * ∫⁻ x, h x ∂ν := by simp [MeasureTheory.lintegral_smul_measure]
          refine ⟨?_, hle_meas (Real.exp eps) _ _ (fun T hT => (hdp_k T hT).2)⟩
          have hle_m : ENNReal.ofReal (Real.exp (-eps)) • learners k (blocks' k) ≤ learners k (blocks k) := by
            intro T
            by_cases hT : MeasurableSet T
            · simpa [MeasureTheory.Measure.smul_apply, smul_eq_mul] using (hdp_k T hT).1
            · obtain ⟨S, hTS, hS, hSe⟩ := MeasureTheory.exists_measurable_superset (learners k (blocks k)) T
              calc ENNReal.ofReal (Real.exp (-eps)) * learners k (blocks' k) T
                  ≤ ENNReal.ofReal (Real.exp (-eps)) * learners k (blocks' k) S :=
                    mul_le_mul_of_nonneg_left (MeasureTheory.measure_mono hTS) bot_le
                _ ≤ learners k (blocks k) S := (hdp_k S hS).1
                _ = learners k (blocks k) T := hSe
          calc ENNReal.ofReal (Real.exp (-eps)) * ∫⁻ x, h x ∂(learners k (blocks' k))
              = ∫⁻ x, h x ∂(ENNReal.ofReal (Real.exp (-eps)) • learners k (blocks' k)) := by
                simp [MeasureTheory.lintegral_smul_measure]
            _ ≤ ∫⁻ x, h x ∂(learners k (blocks k)) :=
                MeasureTheory.lintegral_mono' hle_m le_rfl
        rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ⟨MeasureTheory.lintegral_mono (fun rest => (hinner rest).1),
          MeasureTheory.lintegral_mono (fun rest => (hinner rest).2)⟩
  have heval_meas : Measurable (fun p : (Fin m → F) × Fin m => p.1 p.2) := by
    intro S hS
    have heq : (fun p : (Fin m → F) × Fin m => p.1 p.2) ⁻¹' S =
        ⋃ i : Fin m, (Set.univ.pi (fun j => if j = i then S else Set.univ)) ×ˢ ({i} : Set (Fin m)) := by
      ext ⟨fs, i⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_univ_pi,
        Set.mem_singleton_iff]
      constructor
      · intro h; exact ⟨i, fun j => by split_ifs with hj; subst hj; exact h; trivial, rfl⟩
      · rintro ⟨i, h1, rfl⟩; simpa using h1 i
    rw [heq]
    refine MeasurableSet.iUnion fun i => ?_
    exact (MeasurableSet.univ_pi fun j => by split_ifs; exact hS; exact MeasurableSet.univ).prod
      (measurableSet_singleton i)
  have hν_univ : ∀ bs v, tuneOutputMeasure eps learners pred bs v Set.univ = 1 := fun bs v => by
    dsimp only [tuneOutputMeasure]
    rw [MeasureTheory.Measure.map_apply heval_meas MeasurableSet.univ, Set.preimage_univ,
      hjoint_univ bs v]
  have hdp_out : dpPairDef3 eps
      (tuneOutputMeasure eps learners pred blocks val)
      (tuneOutputMeasure eps learners pred blocks' val') := fun S hS => by
    dsimp only [tuneOutputMeasure]
    rw [MeasureTheory.Measure.map_apply heval_meas hS,
      MeasureTheory.Measure.map_apply heval_meas hS]
    exact hdp_joint _ (heval_meas hS)
  exact ⟨hjoint_univ blocks val, hjoint_univ blocks' val',
    hν_univ blocks val, hν_univ blocks' val',
    hdp_joint, dpPairDef2_of_dpPairDef3 hdp_joint,
    hdp_out, dpPairDef2_of_dpPairDef3 hdp_out⟩

lemma tune_tail_real {m : ℕ} (hm : 0 < m) {eps delta : ℝ} (heps : 0 < eps) (hdelta : 0 < delta)
    (z : Fin m → ℝ) (zMin : ℝ) (j0 : Fin m) (hj0 : z j0 = zMin)
    (badF : Finset (Fin m))
    (hbad : ∀ i ∈ badF, zMin + 2 * Real.log ((m : ℝ) / delta) / eps < z i) :
    ∑ i ∈ badF, tuneWeight eps z i ≤ delta := by
  have hden_ge : Real.exp (-eps * zMin / 2) ≤ ∑ j : Fin m, Real.exp (-eps * z j / 2) := by
    have hterm : Real.exp (-eps * z j0 / 2) ≤ ∑ j : Fin m, Real.exp (-eps * z j / 2) :=
      Finset.single_le_sum (f := fun j : Fin m => Real.exp (-eps * z j / 2))
        (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j0)
    rwa [hj0] at hterm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpt : ∀ i ∈ badF, tuneWeight eps z i ≤ delta / (m : ℝ) := by
    intro i hi
    have hbad_i : zMin + 2 * Real.log ((m : ℝ) / delta) / eps < z i := hbad i hi
    dsimp only [tuneWeight]
    calc Real.exp (-eps * z i / 2) / ∑ j : Fin m, Real.exp (-eps * z j / 2)
        ≤ Real.exp (-eps * z i / 2) / Real.exp (-eps * zMin / 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden_ge
      _ = Real.exp (-eps * (z i - zMin) / 2) := by rw [← Real.exp_sub]; congr 1; ring
      _ ≤ Real.exp (-Real.log ((m : ℝ) / delta)) := by
          apply Real.exp_le_exp.mpr
          have hmul := mul_lt_mul_of_pos_left
            (show 2 * Real.log ((m : ℝ) / delta) / eps < z i - zMin by linarith) heps
          have hsimp : eps * (2 * Real.log ((m : ℝ) / delta) / eps) = 2 * Real.log ((m : ℝ) / delta) := by
            field_simp [heps.ne']
          linarith
      _ = delta / (m : ℝ) := by
          rw [Real.exp_neg, Real.exp_log (div_pos hm_pos hdelta), inv_div]
  calc ∑ i ∈ badF, tuneWeight eps z i
      ≤ ∑ _i ∈ badF, (delta / (m : ℝ)) := Finset.sum_le_sum hpt
    _ = (badF.card : ℝ) * (delta / (m : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) * (delta / (m : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hc : badF.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ badF
        exact_mod_cast hc
    _ = delta := by field_simp [hm_pos.ne']

theorem aux_prove_claim_18 : aux_claim_18 := by
  intro m hm eps delta heps hdelta z
  dsimp only
  let zMin : ℝ := Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ z
  have huniv : tuneMeasure eps z Set.univ = 1 := tuneMeasure_univ hm eps z
  refine ⟨huniv, ?_⟩
  let good : Set (Fin m) := {i : Fin m | z i ≤ zMin + 2 * Real.log ((m : ℝ) / delta) / eps}
  let bad : Set (Fin m) := goodᶜ
  have hbad_le : (tuneMeasure eps z).real bad ≤ delta := by
    let badF : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i ∈ bad)
    have hcomp : tuneMeasure eps z bad = ∑ i ∈ badF, ENNReal.ofReal (tuneWeight eps z i) := by
      dsimp only [tuneMeasure, badF]
      rw [measure_finset_sum_apply]
      simp only [MeasureTheory.Measure.smul_apply,
        MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.of_discrete),
        Set.indicator_apply, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_filter]
    have hsum_nn : ∀ i : Fin m, 0 ≤ tuneWeight eps z i := fun i => (tuneWeight_pos hm eps z i).le
    rw [MeasureTheory.measureReal_def, hcomp,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hsum_nn i),
      ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => hsum_nn i))]
    obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ z
    exact tune_tail_real hm heps hdelta z zMin j0 hj0.symm badF fun i hi => by
      have := (Finset.mem_filter.mp hi).2
      simpa [bad, good, not_le] using this
  haveI : MeasureTheory.IsProbabilityMeasure (tuneMeasure eps z) := ⟨huniv⟩
  have hcomp_eq : (tuneMeasure eps z).real good + (tuneMeasure eps z).real bad = 1 := by
    rw [← MeasureTheory.measureReal_union disjoint_compl_right MeasurableSet.of_discrete,
      Set.union_compl_self, MeasureTheory.probReal_univ]
  linarith

-- ============================================================================
-- Section G: Block 4 - Gamma distribution, Lemma 4 (aux_claim_9), Lemma 3 (aux_claim_10)
-- ============================================================================

lemma gammaDensity_nonneg (k : ℕ) {theta : ℝ} (htheta : 0 < theta) (x : ℝ) :
    0 ≤ gammaDensity k theta x := by
  dsimp only [gammaDensity]
  split_ifs with hx
  · exact div_nonneg (mul_nonneg (pow_nonneg hx.le _) (Real.exp_pos _).le)
      (mul_nonneg (Nat.cast_nonneg _) (pow_pos htheta k).le)
  · exact le_rfl

lemma gammaDensity_measurable (k : ℕ) (theta : ℝ) :
    Measurable (gammaDensity k theta) := by
  change Measurable (fun x : ℝ =>
    if 0 < x then x ^ (k - 1) * Real.exp (-x / theta) / ((Nat.factorial (k - 1) : ℝ) * theta ^ k) else 0)
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  fun_prop

lemma expMeasure_Ioi_eq {theta : ℝ} (htheta : 0 < theta) {a : ℝ} (ha : 0 ≤ a) :
    expMeasure theta (Set.Ioi a) = ENNReal.ofReal (Real.exp (-a / theta)) := by
  dsimp only [expMeasure, gammaMeasure]
  rw [MeasureTheory.withDensity_apply _ measurableSet_Ioi]
  have hcongr : ∫⁻ x in Set.Ioi a, ENNReal.ofReal (gammaDensity 1 theta x) =
      ∫⁻ x in Set.Ioi a, ENNReal.ofReal (theta⁻¹ * Real.exp (-(theta⁻¹) * x)) := by
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx_pos : 0 < x := lt_of_le_of_lt ha (Set.mem_Ioi.mp hx)
    dsimp only [gammaDensity]
    rw [if_pos hx_pos]
    congr 1; simp [Nat.factorial]; ring_nf
  rw [hcongr]
  have hint : MeasureTheory.IntegrableOn
      (fun x : ℝ => theta⁻¹ * Real.exp (-(theta⁻¹) * x)) (Set.Ioi a) MeasureTheory.volume :=
    (integrableOn_exp_mul_Ioi (by have := inv_pos.mpr htheta; linarith) a).const_mul theta⁻¹
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => by positivity)]
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by have := inv_pos.mpr htheta; linarith) a]
  congr 1; field_simp [htheta.ne']

lemma expMeasure_univ {theta : ℝ} (htheta : 0 < theta) :
    expMeasure theta Set.univ = 1 := by
  have hIic0 : expMeasure theta (Set.Iic 0) = 0 := by
    dsimp only [expMeasure, gammaMeasure]
    rw [MeasureTheory.withDensity_apply _ measurableSet_Iic]
    have h0 : ∫⁻ x in Set.Iic (0 : ℝ), ENNReal.ofReal (gammaDensity 1 theta x) =
        ∫⁻ _x in Set.Iic (0 : ℝ), (0 : ENNReal) :=
      MeasureTheory.setLIntegral_congr_fun measurableSet_Iic fun x hx => by
        dsimp only [gammaDensity]
        rw [if_neg (not_lt.mpr (Set.mem_Iic.mp hx)), ENNReal.ofReal_zero]
    rw [h0, MeasureTheory.lintegral_zero]
  have hcompl : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := Set.Iic_union_Ioi.symm
  rw [hcompl, MeasureTheory.measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
    hIic0, zero_add, expMeasure_Ioi_eq htheta le_rfl]
  simp

lemma gammaMeasure_integral_one {k : ℕ} (hk : 0 < k) {theta : ℝ} (htheta : 0 < theta) :
    gammaMeasure k theta Set.univ = 1 := by
  have hIic0 : gammaMeasure k theta (Set.Iic 0) = 0 := by
    dsimp only [gammaMeasure]
    rw [MeasureTheory.withDensity_apply _ measurableSet_Iic]
    have h0 : ∫⁻ x in Set.Iic (0 : ℝ), ENNReal.ofReal (gammaDensity k theta x) =
        ∫⁻ _x in Set.Iic (0 : ℝ), (0 : ENNReal) :=
      MeasureTheory.setLIntegral_congr_fun measurableSet_Iic fun x hx => by
        dsimp only [gammaDensity]
        rw [if_neg (not_lt.mpr (Set.mem_Iic.mp hx)), ENNReal.ofReal_zero]
    rw [h0, MeasureTheory.lintegral_zero]
  have hcompl : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := Set.Iic_union_Ioi.symm
  rw [hcompl, MeasureTheory.measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, hIic0, zero_add]
  dsimp only [gammaMeasure]
  rw [MeasureTheory.withDensity_apply _ measurableSet_Ioi]
  -- Substitute u = x / theta using Real.Gamma_eq_integral
  have hg := Real.Gamma_eq_integral (show (0 : ℝ) < (k : ℝ) from Nat.cast_pos.mpr hk)
  have hfac : Real.Gamma (k : ℝ) = (Nat.factorial (k - 1) : ℝ) := by
    cases k with
    | zero => exact (Nat.not_lt_zero 0 hk).elim
    | succ k' => simp [Real.Gamma_nat_eq_factorial]
  rw [hfac] at hg
  have hscale : ∫ x in Set.Ioi 0, Real.exp (-x / theta) * x ^ (k - 1) =
      (Nat.factorial (k - 1) : ℝ) * theta ^ k := by
    have h1 : ∫ x in Set.Ioi 0, Real.exp (-(x / theta)) * (x / theta) ^ (k - 1) =
        theta * ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ (k - 1) := by
      have hsub := MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ => Real.exp (-u) * u ^ (k - 1)) 0 (inv_pos.mpr htheta)
      simp only [mul_zero, inv_inv, smul_eq_mul] at hsub
      simpa [div_eq_inv_mul] using hsub
    have hgam : ∫ u in Set.Ioi 0, Real.exp (-u) * u ^ (k - 1) = (Nat.factorial (k - 1) : ℝ) := by
      rw [hg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      congr 1
      have hnat : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk]; simp
      rw [hnat, Real.rpow_natCast]
    rw [hgam] at h1
    have hpow : ∫ x in Set.Ioi 0, Real.exp (-(x / theta)) * (x / theta) ^ (k - 1) =
        (theta ^ (k - 1))⁻¹ * ∫ x in Set.Ioi 0, Real.exp (-x / theta) * x ^ (k - 1) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      rw [div_pow, neg_div]; ring
    rw [hpow] at h1
    have htp : theta ^ (k - 1) ≠ 0 := (pow_pos htheta (k - 1)).ne'
    have hmul := congrArg (fun z => theta ^ (k - 1) * z) h1
    simp only [← mul_assoc, mul_inv_cancel₀ htp, one_mul] at hmul
    rw [hmul]
    cases k with
    | zero => exact (Nat.not_lt_zero 0 hk).elim
    | succ k' => simp [pow_succ]; ring
  have hden_pos : 0 < (Nat.factorial (k - 1) : ℝ) * theta ^ k :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos htheta k)
  have hint : MeasureTheory.IntegrableOn (gammaDensity k theta) (Set.Ioi 0) MeasureTheory.volume := by
    have hbase : MeasureTheory.IntegrableOn
        (fun u : ℝ => Real.exp (-u) * u ^ (k - 1)) (Set.Ioi 0) MeasureTheory.volume := by
      have h0 := Real.GammaIntegral_convergent (show (0 : ℝ) < (k : ℝ) from Nat.cast_pos.mpr hk)
      refine h0.congr_fun (fun u _ => ?_) measurableSet_Ioi
      dsimp only
      have hnat : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk]; simp
      rw [hnat, Real.rpow_natCast]
    have hbase_ind : MeasureTheory.Integrable
        ((Set.Ioi (0 : ℝ)).indicator fun u : ℝ => Real.exp (-u) * u ^ (k - 1)) MeasureTheory.volume :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr hbase
    have hcomp := hbase_ind.comp_mul_left' (inv_ne_zero htheta.ne')
    have hcomp' : MeasureTheory.IntegrableOn
        (fun x : ℝ => Real.exp (-x / theta) * (x / theta) ^ (k - 1)) (Set.Ioi 0) MeasureTheory.volume := by
      refine ((MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mp ?_).congr_fun
        (fun x _ => rfl) measurableSet_Ioi
      refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
      have hiff : theta⁻¹ * x ∈ Set.Ioi (0 : ℝ) ↔ x ∈ Set.Ioi (0 : ℝ) := by
        simp [Set.mem_Ioi, mul_pos_iff_of_pos_left (inv_pos.mpr htheta)]
      dsimp only
      by_cases hx : x ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]; simp [div_eq_inv_mul, neg_div]
      · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
    have hsc : MeasureTheory.IntegrableOn
        (fun x : ℝ => (1 / ((Nat.factorial (k - 1) : ℝ) * theta)) *
          (Real.exp (-x / theta) * (x / theta) ^ (k - 1))) (Set.Ioi 0) MeasureTheory.volume :=
      MeasureTheory.Integrable.const_mul hcomp' _
    refine MeasureTheory.IntegrableOn.congr_fun hsc (fun x hx => ?_) measurableSet_Ioi
    dsimp only [gammaDensity]; rw [if_pos (Set.mem_Ioi.mp hx), div_pow]
    have hpow : theta * theta ^ (k - 1) = theta ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    have hfact_ne : (Nat.factorial (k - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← hpow]; field_simp [htheta.ne', hfact_ne]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (gammaDensity_nonneg k htheta))]
  have heq : ∫ x in Set.Ioi 0, gammaDensity k theta x =
      (∫ x in Set.Ioi 0, Real.exp (-x / theta) * x ^ (k - 1)) /
        ((Nat.factorial (k - 1) : ℝ) * theta ^ k) := by
    rw [← MeasureTheory.integral_div]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    dsimp only [gammaDensity]; rw [if_pos (Set.mem_Ioi.mp hx)]; ring
  rw [heq, hscale, div_self hden_pos.ne', ENNReal.ofReal_one]

lemma gammaMeasure_conv_exp {k : ℕ} (hk : 0 < k) {theta : ℝ} (htheta : 0 < theta) :
    ((gammaMeasure k theta).prod (expMeasure theta)).map (fun p : ℝ × ℝ => p.1 + p.2) =
      gammaMeasure (k + 1) theta := by
  haveI : MeasureTheory.IsProbabilityMeasure (gammaMeasure k theta) :=
    ⟨gammaMeasure_integral_one hk htheta⟩
  haveI : MeasureTheory.IsProbabilityMeasure (expMeasure theta) :=
    ⟨expMeasure_univ htheta⟩
  ext S hS
  rw [MeasureTheory.Measure.map_apply (f := fun p : ℝ × ℝ => p.1 + p.2)
    (measurable_fst.add measurable_snd) hS]
  have hS_pre : MeasurableSet ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' S) :=
    (measurable_fst.add measurable_snd) hS
  rw [MeasureTheory.Measure.prod_apply hS_pre]
  have hstep1 : ∫⁻ x, expMeasure theta (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' S))
        ∂(gammaMeasure k theta) =
      ∫⁻ x, ENNReal.ofReal (gammaDensity k theta x) *
        ∫⁻ y, ENNReal.ofReal (gammaDensity 1 theta y) *
          S.indicator (fun _ => (1 : ENNReal)) (x + y) ∂MeasureTheory.volume
        ∂MeasureTheory.volume := by
    have hrew_g : gammaMeasure k theta =
        MeasureTheory.volume.withDensity (ENNReal.ofReal ∘ gammaDensity k theta) := rfl
    rw [hrew_g, MeasureTheory.lintegral_withDensity_eq_lintegral_mul _
      (ENNReal.measurable_ofReal.comp (gammaDensity_measurable k theta))]
    · refine MeasureTheory.lintegral_congr fun x => ?_
      dsimp only [Pi.mul_apply, Function.comp_apply, expMeasure, gammaMeasure]
      congr 1
      have hpre_x : MeasurableSet (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' S)) :=
        (measurable_const.add measurable_id) hS
      rw [MeasureTheory.withDensity_apply _ hpre_x,
        ← MeasureTheory.lintegral_indicator hpre_x]
      refine MeasureTheory.lintegral_congr fun y => ?_
      by_cases hmem : x + y ∈ S <;> simp [Set.indicator, hmem]
    · -- measurability of inner function
      have hprod_meas : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (gammaDensity 1 theta p.2) *
            S.indicator (fun _ => (1 : ENNReal)) (p.1 + p.2)) :=
        (ENNReal.measurable_ofReal.comp ((gammaDensity_measurable 1 theta).comp measurable_snd)).mul
          ((measurable_const.indicator hS).comp (measurable_fst.add measurable_snd))
      have heq_f : (fun x : ℝ => expMeasure theta (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' S))) =
          fun x => ∫⁻ y, ENNReal.ofReal (gammaDensity 1 theta y) *
            S.indicator (fun _ => (1 : ENNReal)) (x + y) ∂MeasureTheory.volume := by
        ext x
        have hpre_x : MeasurableSet (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' S)) :=
          (measurable_const.add measurable_id) hS
        dsimp only [expMeasure, gammaMeasure]
        rw [MeasureTheory.withDensity_apply _ hpre_x, ← MeasureTheory.lintegral_indicator hpre_x]
        refine MeasureTheory.lintegral_congr fun y => ?_
        by_cases hmem : x + y ∈ S <;> simp [Set.indicator, hmem]
      rw [heq_f]
      exact hprod_meas.lintegral_prod_right'
  rw [hstep1]
  have hshift : ∫⁻ x, ENNReal.ofReal (gammaDensity k theta x) *
        ∫⁻ y, ENNReal.ofReal (gammaDensity 1 theta y) *
          S.indicator (fun _ => (1 : ENNReal)) (x + y) ∂MeasureTheory.volume
        ∂MeasureTheory.volume =
      ∫⁻ x, ∫⁻ u, ENNReal.ofReal (gammaDensity k theta x) *
        ENNReal.ofReal (gammaDensity 1 theta (u - x)) *
          S.indicator (fun _ => (1 : ENNReal)) u ∂MeasureTheory.volume
        ∂MeasureTheory.volume := by
    refine MeasureTheory.lintegral_congr fun x => ?_
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have htr := MeasureTheory.lintegral_sub_right_eq_self
      (fun u : ℝ => ENNReal.ofReal (gammaDensity k theta x) *
        ENNReal.ofReal (gammaDensity 1 theta (u - x)) *
          S.indicator (fun _ => (1 : ENNReal)) u) (-x) (μ := MeasureTheory.volume)
    rw [← htr]
    refine MeasureTheory.lintegral_congr fun y => ?_
    have : y - -x = x + y := by ring
    rw [this, mul_assoc]; congr 2; ring_nf
  rw [hshift, MeasureTheory.lintegral_lintegral_swap]
  · dsimp only [gammaMeasure]
    rw [MeasureTheory.withDensity_apply _ hS, ← MeasureTheory.lintegral_indicator hS]
    refine MeasureTheory.lintegral_congr fun u => ?_
    by_cases huS : u ∈ S
    · simp only [Set.indicator_of_mem huS, mul_one]
      by_cases hu_pos : 0 < u
      · have hcongr : ∫⁻ x, ENNReal.ofReal (gammaDensity k theta x) *
            ENNReal.ofReal (gammaDensity 1 theta (u - x)) ∂MeasureTheory.volume =
          ∫⁻ x in Set.Ioo 0 u, ENNReal.ofReal
            ((Real.exp (-u / theta) / ((Nat.factorial (k - 1) : ℝ) * theta ^ (k + 1))) *
              x ^ (k - 1)) ∂MeasureTheory.volume := by
          rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo]
          refine MeasureTheory.lintegral_congr fun x => ?_
          by_cases hx : x ∈ Set.Ioo 0 u
          · rw [Set.indicator_of_mem hx, ← ENNReal.ofReal_mul (gammaDensity_nonneg k htheta x)]
            congr 1
            dsimp only [gammaDensity]
            rw [if_pos hx.1, if_pos (by linarith [hx.2] : 0 < u - x)]
            simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, pow_one, pow_zero]
            have hexp : Real.exp (-x / theta) * Real.exp (-(u - x) / theta) = Real.exp (-u / theta) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [← hexp, pow_succ]; ring
          · rw [Set.indicator_of_notMem hx]
            dsimp only [gammaDensity]
            by_cases h1 : 0 < x
            · have h2 : ¬ (0 < u - x) := fun hpos => hx ⟨h1, by linarith⟩
              rw [if_neg h2, ENNReal.ofReal_zero, mul_zero]
            · rw [if_neg h1, ENNReal.ofReal_zero, zero_mul]
        rw [hcongr]
        have hint_x : MeasureTheory.IntegrableOn
            (fun x : ℝ => (Real.exp (-u / theta) / ((Nat.factorial (k - 1) : ℝ) * theta ^ (k + 1))) *
              x ^ (k - 1)) (Set.Ioo 0 u) MeasureTheory.volume :=
          ((continuous_pow (k - 1)).const_mul _).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_x
          (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => by
            have := pow_nonneg hx.1.le (k - 1); positivity)]
        congr 1
        have hpow_int : ∫ x in (0 : ℝ)..u, x ^ (k - 1) = u ^ k / (k : ℝ) := by
          have hk_eq0 : k - 1 + 1 = k := by omega
          have hder : ∀ x ∈ Set.uIcc (0 : ℝ) u,
              HasDerivAt (fun t : ℝ => t ^ k / (k : ℝ)) (x ^ (k - 1)) x := fun x _ => by
            have h := (hasDerivAt_pow k x).div_const (k : ℝ)
            exact h.congr_deriv (by
              have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
              field_simp [hk_ne])
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
            ((continuous_pow (k - 1)).intervalIntegrable 0 u)]
          simp [zero_pow hk.ne']
        rw [MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hu_pos.le,
          hpow_int]
        dsimp only [gammaDensity]
        rw [if_pos hu_pos, show k + 1 - 1 = k by omega]
        have hfac : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
          cases k with
          | zero => exact (Nat.not_lt_zero 0 hk).elim
          | succ k' => simp [Nat.factorial_succ]
        rw [hfac]
        have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
        have hf_ne : (Nat.factorial (k - 1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
        have ht_ne : theta ^ (k + 1) ≠ 0 := (pow_pos htheta (k + 1)).ne'
        field_simp [hk_ne, hf_ne, ht_ne]
      · have h0 : ∫⁻ x, ENNReal.ofReal (gammaDensity k theta x) *
            ENNReal.ofReal (gammaDensity 1 theta (u - x)) ∂MeasureTheory.volume = 0 := by
          refine (MeasureTheory.lintegral_congr fun x => ?_).trans MeasureTheory.lintegral_zero
          dsimp only [gammaDensity]
          by_cases h1 : 0 < x
          · rw [if_neg (by linarith : ¬ 0 < u - x), ENNReal.ofReal_zero, mul_zero]
          · rw [if_neg h1, ENNReal.ofReal_zero, zero_mul]
        rw [h0]
        dsimp only [gammaDensity]
        rw [if_neg hu_pos, ENNReal.ofReal_zero]
    · simp [Set.indicator_of_notMem huS]
  · refine (Measurable.mul ?_ ?_).aemeasurable
    · exact (ENNReal.measurable_ofReal.comp ((gammaDensity_measurable k theta).comp measurable_fst)).mul
        (ENNReal.measurable_ofReal.comp ((gammaDensity_measurable 1 theta).comp
          (measurable_snd.sub measurable_fst)))
    · exact (measurable_const.indicator hS).comp measurable_snd

-- === MODULE: M06_Base.lean ===
lemma gammaMeasure_eq_pi_sum {k : ℕ} (hk : 0 < k) {theta : ℝ} (htheta : 0 < theta) :
    gammaMeasure k theta =
      (MeasureTheory.Measure.pi (fun _ : Fin k => expMeasure theta)).map
        (fun x : Fin k → ℝ => ∑ i : Fin k, x i) := by
  haveI : MeasureTheory.IsProbabilityMeasure (expMeasure theta) := ⟨expMeasure_univ htheta⟩
  induction k with
  | zero => exact (Nat.not_lt_zero 0 hk).elim
  | succ k' ih =>
    cases k' with
    | zero =>
      ext S hS
      rw [MeasureTheory.Measure.map_apply (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i) hS]
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 1 => expMeasure theta) 0
      have hpre : (fun x : Fin 1 → ℝ => ∑ i : Fin 1, x i) ⁻¹' S =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 => ℝ) 0) ⁻¹' (S ×ˢ Set.univ) := by
        ext x; simp [Fin.sum_univ_one]
      rw [hpre, hmp.measure_preimage (hS.prod MeasurableSet.univ).nullMeasurableSet,
        MeasureTheory.Measure.prod_prod, MeasureTheory.measure_univ, mul_one]
      rfl
    | succ k'' =>
      have hk_pos : 0 < k'' + 1 := Nat.succ_pos k''
      have hih := ih hk_pos
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (k'' + 2) => expMeasure theta) 0
      have hcomp :
          (MeasureTheory.Measure.pi (fun _ : Fin (k'' + 2) => expMeasure theta)).map
            (fun x : Fin (k'' + 2) → ℝ => ∑ i : Fin (k'' + 2), x i) =
          (((MeasureTheory.Measure.pi (fun _ : Fin (k'' + 1) => expMeasure theta)).prod (expMeasure theta)).map
            (fun p : (Fin (k'' + 1) → ℝ) × ℝ => (∑ i : Fin (k'' + 1), p.1 i) + p.2)) := by
        have hm1 : Measurable (fun p : (Fin (k'' + 1) → ℝ) × ℝ => (∑ i : Fin (k'' + 1), p.1 i) + p.2) :=
          (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp measurable_fst).add measurable_snd
        have hm2 : Measurable (fun x : Fin (k'' + 2) → ℝ => ∑ i : Fin (k'' + 2), x i) :=
          Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
        ext S hS
        rw [MeasureTheory.Measure.map_apply hm2 hS, MeasureTheory.Measure.map_apply hm1 hS]
        have hswap := (MeasureTheory.Measure.measurePreserving_swap
          (μ := expMeasure theta)
          (ν := MeasureTheory.Measure.pi (fun _ : Fin (k'' + 1) => expMeasure theta))).comp hmp
        have hpre : (fun x : Fin (k'' + 2) → ℝ => ∑ i : Fin (k'' + 2), x i) ⁻¹' S =
            ((Prod.swap ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k'' + 2) => ℝ) 0)) ⁻¹'
              ((fun p : (Fin (k'' + 1) → ℝ) × ℝ => (∑ i : Fin (k'' + 1), p.1 i) + p.2) ⁻¹' S) := by
          ext x
          change (∑ i : Fin (k'' + 2), x i) ∈ S ↔ (∑ i : Fin (k'' + 1), x i.succ) + x 0 ∈ S
          rw [Fin.sum_univ_succ, add_comm]
        have hcomp_m : Measurable (Prod.swap ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k'' + 2) => ℝ) 0) :=
          measurable_swap.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k'' + 2) => ℝ) 0).measurable
        rw [hpre, hswap.measure_preimage (hm1 hS).nullMeasurableSet]
      rw [hcomp]
      have hfactor :
          (((MeasureTheory.Measure.pi (fun _ : Fin (k'' + 1) => expMeasure theta)).prod (expMeasure theta)).map
            (fun p : (Fin (k'' + 1) → ℝ) × ℝ => (∑ i : Fin (k'' + 1), p.1 i) + p.2)) =
          (((MeasureTheory.Measure.pi (fun _ : Fin (k'' + 1) => expMeasure theta)).map
            (fun x : Fin (k'' + 1) → ℝ => ∑ i : Fin (k'' + 1), x i)).prod (expMeasure theta)).map
            (fun p : ℝ × ℝ => p.1 + p.2) := by
        have hm_sum : Measurable (fun x : Fin (k'' + 1) → ℝ => ∑ i : Fin (k'' + 1), x i) :=
          Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
        haveI : MeasureTheory.IsProbabilityMeasure (gammaMeasure (k'' + 1) theta) :=
          ⟨gammaMeasure_integral_one hk_pos htheta⟩
        haveI : MeasureTheory.SigmaFinite
            ((MeasureTheory.Measure.pi (fun _ : Fin (k'' + 1) => expMeasure theta)).map
              (fun x : Fin (k'' + 1) → ℝ => ∑ i : Fin (k'' + 1), x i)) := by
          rw [← hih]; infer_instance
        ext S hS
        rw [MeasureTheory.Measure.map_apply (f := fun p : (Fin (k'' + 1) → ℝ) × ℝ => (∑ i, p.1 i) + p.2)
            ((hm_sum.comp measurable_fst).add measurable_snd) hS,
          MeasureTheory.Measure.map_apply (f := fun p : ℝ × ℝ => p.1 + p.2)
            (measurable_fst.add measurable_snd) hS,
          MeasureTheory.Measure.prod_apply (s := (fun p : (Fin (k'' + 1) → ℝ) × ℝ => (∑ i, p.1 i) + p.2) ⁻¹' S)
            (((hm_sum.comp measurable_fst).add measurable_snd) hS),
          MeasureTheory.Measure.prod_apply (s := (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' S)
            ((measurable_fst.add measurable_snd) hS),
          MeasureTheory.lintegral_map (f := fun x => expMeasure theta (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' S)))
            (g := fun x : Fin (k'' + 1) → ℝ => ∑ i : Fin (k'' + 1), x i)
            ((measurable_measure_prodMk_left ((measurable_fst.add measurable_snd) hS))) hm_sum]
        rfl
      rw [hfactor, ← hih, gammaMeasure_conv_exp hk_pos htheta]

theorem aux_prove_claim_9 : aux_claim_9 := by
  intro k hk theta delta htheta hdelta
  have heq := gammaMeasure_eq_pi_sum hk htheta
  have huniv := gammaMeasure_integral_one hk htheta
  haveI : MeasureTheory.IsProbabilityMeasure (gammaMeasure k theta) := ⟨huniv⟩
  haveI : MeasureTheory.IsProbabilityMeasure (expMeasure theta) := ⟨expMeasure_univ htheta⟩
  refine ⟨heq, huniv, ?_⟩
  by_cases hdk : (k : ℝ) ≤ delta
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnn : 0 ≤ (gammaMeasure k theta).real (Set.Iio ((k : ℝ) * theta * Real.log ((k : ℝ) / delta))) :=
      MeasureTheory.measureReal_nonneg
    linarith
  · push_neg at hdk
    set t : ℝ := theta * Real.log ((k : ℝ) / delta)
    have hlog_pos : 0 < Real.log ((k : ℝ) / delta) :=
      Real.log_pos (by rw [one_lt_div hdelta]; exact hdk)
    have ht_pos : 0 < t := mul_pos htheta hlog_pos
    have hbox_sub : Set.univ.pi (fun _ : Fin k => Set.Iio t) ⊆
        (fun x : Fin k → ℝ => ∑ i : Fin k, x i) ⁻¹' Set.Iio ((k : ℝ) * t) := by
      intro x hx
      change ∑ i : Fin k, x i < (k : ℝ) * t
      have hlt : ∑ i : Fin k, x i < ∑ _i : Fin k, t :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          (fun i _ => hx i trivial)
      simpa [Finset.sum_const, nsmul_eq_mul] using hlt
    have hIio_val : expMeasure theta (Set.Iio t) = ENNReal.ofReal (1 - delta / (k : ℝ)) := by
      have hu : expMeasure theta (Set.Iio t) + expMeasure theta (Set.Ici t) = 1 := by
        rw [← MeasureTheory.measure_union (Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2 h1) measurableSet_Ici,
          Set.Iio_union_Ici, expMeasure_univ htheta]
      have hIci_val : expMeasure theta (Set.Ici t) = ENNReal.ofReal (delta / (k : ℝ)) := by
        have hIio_eq : expMeasure theta (Set.Ioi t) = ENNReal.ofReal (delta / (k : ℝ)) := by
          rw [expMeasure_Ioi_eq htheta ht_pos.le]
          congr 1
          have harg : -t / theta = -Real.log ((k : ℝ) / delta) := by
            dsimp only [t]; field_simp [htheta.ne']
          rw [harg, Real.exp_neg, Real.exp_log (div_pos (Nat.cast_pos.mpr hk) hdelta), inv_div]
        have hpt : expMeasure theta {t} = 0 := by
          dsimp only [expMeasure, gammaMeasure]
          rw [MeasureTheory.withDensity_apply _ (measurableSet_singleton t)]
          simp [MeasureTheory.Measure.restrict_singleton, MeasureTheory.lintegral_zero]
        rw [show Set.Ici t = {t} ∪ Set.Ioi t by ext x; simp [le_iff_eq_or_lt, eq_comm],
          MeasureTheory.measure_union (by simp) measurableSet_Ioi, hpt, zero_add, hIio_eq]
      rw [hIci_val] at hu
      have hle1 : delta / (k : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hk)).mpr hdk.le
      have hsum : ENNReal.ofReal (1 - delta / (k : ℝ)) + ENNReal.ofReal (delta / (k : ℝ)) = 1 := by
        rw [← ENNReal.ofReal_add (by linarith) (by positivity), sub_add_cancel, ENNReal.ofReal_one]
      rw [add_comm] at hu
      rw [add_comm (ENNReal.ofReal (1 - delta / (k : ℝ)))] at hsum
      exact (ENNReal.add_right_inj (ENNReal.ofReal_ne_top (r := delta / (k : ℝ)))).mp
        (hu.trans hsum.symm)
    have hmeas_ge : ENNReal.ofReal ((1 - delta / (k : ℝ)) ^ k) ≤
        gammaMeasure k theta (Set.Iio ((k : ℝ) * theta * Real.log ((k : ℝ) / delta))) := by
      rw [heq, MeasureTheory.Measure.map_apply
        (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i) measurableSet_Iio]
      have hmul_eq : (k : ℝ) * theta * Real.log ((k : ℝ) / delta) = (k : ℝ) * t := by
        dsimp only [t]; ring
      rw [hmul_eq]
      calc ENNReal.ofReal ((1 - delta / (k : ℝ)) ^ k)
          = (ENNReal.ofReal (1 - delta / (k : ℝ))) ^ k :=
            ENNReal.ofReal_pow (by have := (div_le_one (Nat.cast_pos.mpr hk)).mpr hdk.le; linarith) k
        _ = ∏ _i : Fin k, expMeasure theta (Set.Iio t) := by
            simp [hIio_val, Finset.prod_const]
        _ = MeasureTheory.Measure.pi (fun _ : Fin k => expMeasure theta)
              (Set.univ.pi (fun _ : Fin k => Set.Iio t)) :=
            (MeasureTheory.Measure.pi_pi _ _).symm
        _ ≤ _ := MeasureTheory.measure_mono hbox_sub
    have hreal := ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) hmeas_ge
    rw [ENNReal.toReal_ofReal (pow_nonneg (by
      have := (div_le_one (Nat.cast_pos.mpr hk)).mpr hdk.le; linarith) k)] at hreal
    have hbern : 1 - (k : ℝ) * (delta / (k : ℝ)) ≤ (1 - delta / (k : ℝ)) ^ k := by
      have h0 := one_add_mul_le_pow (a := -(delta / (k : ℝ))) (by
        have : delta / (k : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hk)).mpr hdk.le
        linarith) k
      simpa [sub_eq_add_neg, mul_neg] using h0
    have hsimp : (k : ℝ) * (delta / (k : ℝ)) = delta := by
      field_simp [(Nat.cast_pos.mpr hk).ne']
    rw [hsimp] at hbern
    exact hbern.trans hreal

-- Polar-coordinate norm law of Algorithm 1 noise: ||b|| ~ Gamma(d, 1/beta)
lemma outputPerturbMeasure_norm_eq_gamma {d : ℕ} (hd : 0 < d) {beta : ℝ} (hbeta : 0 < beta) :
    (outputPerturbMeasure d beta 0).map (fun b => ‖b‖) = gammaMeasure d (1 / beta) := by
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have h0 : (0 : ℕ) < d := hd
    refine ⟨0, EuclideanSpace.single ⟨0, h0⟩ 1, fun heq => ?_⟩
    have := congrFun (congrArg WithLp.ofLp heq) ⟨0, h0⟩
    simp at this
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hvol_pos : 0 < MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [MeasureTheory.measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ 0 one_pos).ne'
      (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume) (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).ne
  have hpolar : ∀ (f : ℝ → ℝ),
      ∫ b : EuclideanSpace ℝ (Fin d), f ‖b‖ =
        (d : ℝ) * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ∫ y in Set.Ioi 0, y ^ (d - 1) * f y := by
    intro f
    have h := MeasureTheory.integral_fun_norm_addHaar (μ := MeasureTheory.volume)
      (E := EuclideanSpace ℝ (Fin d)) f
    rw [hfr] at h
    simpa [nsmul_eq_mul, smul_eq_mul, mul_assoc] using h
  have hgam_int : ∫ y in Set.Ioi 0, y ^ (d - 1) * Real.exp (-beta * y) =
      (Nat.factorial (d - 1) : ℝ) * (1 / beta) ^ d := by
    have h1 := gammaMeasure_integral_one hd (one_div_pos.mpr hbeta)
    have hIic0 : gammaMeasure d (1 / beta) (Set.Iic 0) = 0 := by
      dsimp only [gammaMeasure]
      rw [MeasureTheory.withDensity_apply _ measurableSet_Iic]
      have h0 : ∫⁻ x in Set.Iic 0, ENNReal.ofReal (gammaDensity d (1 / beta) x) = 0 := by
        refine (MeasureTheory.setLIntegral_congr_fun measurableSet_Iic fun x hx => ?_).trans
          MeasureTheory.lintegral_zero
        dsimp only [gammaDensity]; rw [if_neg (not_lt.mpr (Set.mem_Iic.mp hx)), ENNReal.ofReal_zero]
      exact h0
    have hIoi1 : ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (gammaDensity d (1 / beta) x) = 1 := by
      have hu := h1
      rw [show (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 from Set.Iic_union_Ioi.symm,
        MeasureTheory.measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, hIic0, zero_add] at hu
      dsimp only [gammaMeasure] at hu
      rwa [MeasureTheory.withDensity_apply _ measurableSet_Ioi] at hu
    have hdens_int : MeasureTheory.IntegrableOn (gammaDensity d (1 / beta)) (Set.Ioi 0) MeasureTheory.volume := by
      refine ⟨(gammaDensity_measurable d (1 / beta)).aestronglyMeasurable, ?_⟩
      rw [MeasureTheory.hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall (gammaDensity_nonneg d (one_div_pos.mpr hbeta)))]
      rw [hIoi1]; exact ENNReal.one_lt_top
    have hint_eq : ∫ x in Set.Ioi 0, gammaDensity d (1 / beta) x = 1 := by
      have h := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hdens_int
        (Filter.Eventually.of_forall (gammaDensity_nonneg d (one_div_pos.mpr hbeta)))
      rw [hIoi1, ← ENNReal.ofReal_one] at h
      exact ENNReal.ofReal_eq_ofReal_iff
        (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun x _ =>
          gammaDensity_nonneg d (one_div_pos.mpr hbeta) x) zero_le_one |>.mp h
    have hden_pos : 0 < (Nat.factorial (d - 1) : ℝ) * (1 / beta) ^ d :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (one_div_pos.mpr hbeta) d)
    have hrew : ∫ x in Set.Ioi 0, gammaDensity d (1 / beta) x =
        (∫ y in Set.Ioi 0, y ^ (d - 1) * Real.exp (-beta * y)) /
          ((Nat.factorial (d - 1) : ℝ) * (1 / beta) ^ d) := by
      rw [← MeasureTheory.integral_div]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      dsimp only [gammaDensity]; rw [if_pos (Set.mem_Ioi.mp hy)]
      have harg : -y / (1 / beta) = -beta * y := by field_simp [hbeta.ne']
      rw [harg]
    rw [hrew, div_eq_one_iff_eq hden_pos.ne'] at hint_eq
    exact hint_eq
  have halpha_eq : outputPerturbAlpha d beta =
      (d : ℝ) * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ((Nat.factorial (d - 1) : ℝ) * (1 / beta) ^ d) := by
    dsimp only [outputPerturbAlpha]
    rw [hpolar (fun y => Real.exp (-beta * y)), hgam_int]
  have halpha_pos := outputPerturbAlpha_pos d hbeta
  ext S hS
  rw [MeasureTheory.Measure.map_apply continuous_norm.measurable hS]
  dsimp only [outputPerturbMeasure, gammaMeasure]
  rw [MeasureTheory.withDensity_apply _ (continuous_norm.measurable hS),
    MeasureTheory.withDensity_apply _ hS]
  simp only [sub_zero]
  let f : ℝ → ℝ := fun y => S.indicator (fun t => outputPerturbDensity d beta (EuclideanSpace.single ⟨0, hd⟩ t)) y
  let g : ℝ → ℝ := S.indicator (fun y => (1 / outputPerturbAlpha d beta) * Real.exp (-beta * y))
  have hint_b : MeasureTheory.Integrable
      (fun b : EuclideanSpace ℝ (Fin d) => g ‖b‖) MeasureTheory.volume := by
    have h0 := (integrable_exp_neg_mul_norm d hbeta).const_mul (1 / outputPerturbAlpha d beta)
    refine h0.mono' ?_ (Filter.Eventually.of_forall fun b => ?_)
    · exact (((by fun_prop : Continuous fun y : ℝ => (1 / outputPerturbAlpha d beta) * Real.exp (-beta * y)).measurable.indicator hS).comp
        continuous_norm.measurable).aestronglyMeasurable
    · dsimp only [g]; by_cases hb : ‖b‖ ∈ S
      · rw [Set.indicator_of_mem hb, Real.norm_eq_abs, abs_of_pos (mul_pos (one_div_pos.mpr halpha_pos) (Real.exp_pos _))]
      · rw [Set.indicator_of_notMem hb, norm_zero]; positivity
  have hint_y : MeasureTheory.IntegrableOn (gammaDensity d (1 / beta)) S MeasureTheory.volume := by
    have htot := gammaMeasure_integral_one hd (one_div_pos.mpr hbeta)
    refine ⟨(gammaDensity_measurable d (1 / beta)).aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (gammaDensity_nonneg d (one_div_pos.mpr hbeta)))]
    calc ∫⁻ y in S, ENNReal.ofReal (gammaDensity d (1 / beta) y)
        ≤ ∫⁻ y, ENNReal.ofReal (gammaDensity d (1 / beta) y) := MeasureTheory.setLIntegral_le_lintegral _ _
      _ = gammaMeasure d (1 / beta) Set.univ := by
          dsimp only [gammaMeasure]; rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ,
            MeasureTheory.Measure.restrict_univ]
      _ = 1 := htot
      _ < ⊤ := ENNReal.one_lt_top
  have hlhs_eq : ∫⁻ b in (fun b : EuclideanSpace ℝ (Fin d) => ‖b‖) ⁻¹' S,
        ENNReal.ofReal (outputPerturbDensity d beta b) =
      ENNReal.ofReal (∫ b : EuclideanSpace ℝ (Fin d), g ‖b‖) := by
    rw [← MeasureTheory.lintegral_indicator (continuous_norm.measurable hS)]
    have hcongr : ∫⁻ b, ((fun b : EuclideanSpace ℝ (Fin d) => ‖b‖) ⁻¹' S).indicator
          (fun b => ENNReal.ofReal (outputPerturbDensity d beta b)) b =
        ∫⁻ (b : EuclideanSpace ℝ (Fin d)), ENNReal.ofReal (g ‖b‖) := by
      refine MeasureTheory.lintegral_congr fun b => ?_
      dsimp only [g, outputPerturbDensity]
      by_cases hb : ‖b‖ ∈ S <;> simp [Set.indicator, hb]
    rw [hcongr, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_b
      (Filter.Eventually.of_forall fun b => by
        dsimp only [g]; by_cases h : ‖b‖ ∈ S <;> simp [Set.indicator, h] <;> positivity)]
  have hrhs_eq : ∫⁻ y in S, ENNReal.ofReal (gammaDensity d (1 / beta) y) =
      ENNReal.ofReal (∫ y in S, gammaDensity d (1 / beta) y) :=
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_y
      (Filter.Eventually.of_forall (gammaDensity_nonneg d (one_div_pos.mpr hbeta)))).symm
  rw [hlhs_eq, hrhs_eq]
  congr 1
  rw [hpolar g]
  have h1 : ∫ y in Set.Ioi 0, y ^ (d - 1) * g y =
      ∫ y in S ∩ Set.Ioi 0, y ^ (d - 1) * ((1 / outputPerturbAlpha d beta) * Real.exp (-beta * y)) := by
    have heq : (fun y : ℝ => y ^ (d - 1) * g y) =
        S.indicator (fun y => y ^ (d - 1) * ((1 / outputPerturbAlpha d beta) * Real.exp (-beta * y))) := by
      ext y; dsimp only [g]; by_cases hy : y ∈ S <;> simp [Set.indicator, hy]
    rw [heq, MeasureTheory.integral_indicator hS, MeasureTheory.Measure.restrict_restrict hS]
  have h2 : ∫ y in S, gammaDensity d (1 / beta) y = ∫ y in S ∩ Set.Ioi 0, gammaDensity d (1 / beta) y := by
    have heq : ∫ y in S, gammaDensity d (1 / beta) y =
        ∫ y in S, (Set.Ioi 0).indicator (gammaDensity d (1 / beta)) y :=
      MeasureTheory.setIntegral_congr_fun hS fun y _ => by
        by_cases hy : 0 < y
        · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hy)]
        · simp [Set.indicator_of_notMem (show y ∉ Set.Ioi 0 from hy), gammaDensity, hy]
    rw [heq, MeasureTheory.integral_indicator measurableSet_Ioi,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ioi, Set.inter_comm]
  rw [h1, h2, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun (hS.inter measurableSet_Ioi) fun y hy => ?_
  dsimp only [gammaDensity]
  rw [if_pos (Set.mem_Ioi.mp hy.2), halpha_eq]
  have harg : -y / (1 / beta) = -beta * y := by field_simp [hbeta.ne']
  rw [harg]
  have hc_ne : (d : ℝ) * MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_pos.mpr hd).ne' hvol_pos.ne'
  have hf_ne : (Nat.factorial (d - 1) : ℝ) * (1 / beta) ^ d ≠ 0 :=
    mul_ne_zero (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne' (pow_pos (one_div_pos.mpr hbeta) d).ne'
  field_simp [hc_ne, hf_ne]

-- Quadratic smoothness upper bound via 1D monotonicity:
-- If gradH is L-Lipschitz and gradH fStar = 0, then H(fStar + b) - H(fStar) <= (L/2) * ||b||^2
lemma smooth_quadratic_upper {d : ℕ} {L : ℝ}
    {H : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradH : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hH : ∀ f, HasGradientAt H (gradH f) f)
    (hlip : ∀ f g, ‖gradH f - gradH g‖ ≤ L * ‖f - g‖)
    {fStar : EuclideanSpace ℝ (Fin d)} (hmin : ∀ f, H fStar ≤ H f)
    (b : EuclideanSpace ℝ (Fin d)) :
    H (fStar + b) - H fStar ≤ (L / 2) * ‖b‖ ^ 2 := by
  have hg0 : gradH fStar = 0 := grad_eq_zero_of_isMin (hH fStar) hmin
  let φ : ℝ → ℝ := fun t => H (fStar + t • b) - H fStar - (L / 2) * ‖b‖ ^ 2 * t ^ 2
  have hφ_der : ∀ t : ℝ, HasDerivAt φ (inner ℝ (gradH (fStar + t • b)) b - L * ‖b‖ ^ 2 * t) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ => fStar + s • b) b t := by
      simpa [one_smul] using ((hasDerivAt_id t).smul_const b).const_add fStar
    have hcomp : HasDerivAt (fun s : ℝ => H (fStar + s • b)) (inner ℝ (gradH (fStar + t • b)) b) t := by
      have hf := hasGradientAt_iff_hasFDerivAt.mp (hH (fStar + t • b))
      have hc := hf.comp_hasDerivAt t hline
      exact hc.congr_deriv (by simp [InnerProductSpace.toDual_apply_apply])
    have hq : HasDerivAt (fun s : ℝ => (L / 2) * ‖b‖ ^ 2 * s ^ 2) (L * ‖b‖ ^ 2 * t) t := by
      have h := ((hasDerivAt_pow 2 t).const_mul ((L / 2) * ‖b‖ ^ 2))
      convert h using 1; ring
    exact (hcomp.sub_const (H fStar)).sub hq
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (hφ_der t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ_der t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hφ_der t).deriv]
    have hcs : inner ℝ (gradH (fStar + t • b)) b ≤ ‖gradH (fStar + t • b)‖ * ‖b‖ :=
      real_inner_le_norm _ _
    have hbd := hlip (fStar + t • b) fStar
    rw [hg0, sub_zero, show fStar + t • b - fStar = t • b by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hbd
    have hmul := mul_le_mul_of_nonneg_right hbd (norm_nonneg b)
    nlinarith
  have hle : φ 1 ≤ φ 0 := hanti (by simp) (by simp) (by norm_num)
  dsimp only [φ] at hle
  simp only [one_smul, zero_smul, add_zero, sub_self, one_pow, zero_pow two_ne_zero, mul_one, mul_zero] at hle
  linarith

theorem aux_prove_claim_10 : aux_claim_10 := by
  intro n d hn lam eps c eta delta hlam heps hc heta hdelta N gradN hessN loss dloss
    hN hHN hhess_bd hloss hlip D hD fStar hfStar
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set beta : ℝ := (n : ℝ) * lam * eps / 2
  have hbeta_pos : 0 < beta := by positivity
  haveI : MeasureTheory.IsProbabilityMeasure (outputPerturbMeasure d beta fStar) :=
    ⟨outputPerturbMeasure_univ d hbeta_pos fStar⟩
  set bound : ℝ :=
    2 * (d : ℝ) ^ 2 * (c + lam * eta) * (Real.log ((d : ℝ) / delta)) ^ 2 /
      (lam ^ 2 * (n : ℝ) ^ 2 * eps ^ 2)
  have hgrad_lip : ∀ f g : EuclideanSpace ℝ (Fin d),
      ‖((1 / (n : ℝ)) • ∑ i : Fin n, ((D i).2 * dloss ((D i).2 * inner ℝ f (D i).1)) • (D i).1 +
          lam • gradN f) -
        ((1 / (n : ℝ)) • ∑ i : Fin n, ((D i).2 * dloss ((D i).2 * inner ℝ g (D i).1)) • (D i).1 +
          lam • gradN g)‖ ≤ (c + lam * eta) * ‖f - g‖ := by
    intro f g
    have hdiff_eq :
        ((1 / (n : ℝ)) • ∑ i : Fin n, ((D i).2 * dloss ((D i).2 * inner ℝ f (D i).1)) • (D i).1 +
          lam • gradN f) -
        ((1 / (n : ℝ)) • ∑ i : Fin n, ((D i).2 * dloss ((D i).2 * inner ℝ g (D i).1)) • (D i).1 +
          lam • gradN g) =
        (1 / (n : ℝ)) • ∑ i : Fin n,
          ((D i).2 * (dloss ((D i).2 * inner ℝ f (D i).1) -
            dloss ((D i).2 * inner ℝ g (D i).1))) • (D i).1 +
        lam • (gradN f - gradN g) := by
      have hsum_sub :
          ∑ i : Fin n, ((D i).2 * dloss ((D i).2 * inner ℝ f (D i).1)) • (D i).1 -
          ∑ i : Fin n, ((D i).2 * dloss ((D i).2 * inner ℝ g (D i).1)) • (D i).1 =
          ∑ i : Fin n, ((D i).2 * (dloss ((D i).2 * inner ℝ f (D i).1) -
            dloss ((D i).2 * inner ℝ g (D i).1))) • (D i).1 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sub_smul]; congr 1; ring
      rw [← hsum_sub, smul_sub, smul_sub]; abel
    rw [hdiff_eq]
    have hterm_bd : ∀ i : Fin n,
        ‖((D i).2 * (dloss ((D i).2 * inner ℝ f (D i).1) -
          dloss ((D i).2 * inner ℝ g (D i).1))) • (D i).1‖ ≤ c * ‖f - g‖ := by
      intro i
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hdl := hlip.dist_le_mul ((D i).2 * inner ℝ f (D i).1) ((D i).2 * inner ℝ g (D i).1)
      rw [Real.coe_toNNReal c hc, Real.dist_eq, Real.dist_eq] at hdl
      have harg : |(D i).2 * inner ℝ f (D i).1 - (D i).2 * inner ℝ g (D i).1| ≤
          |(D i).2| * ‖f - g‖ * ‖(D i).1‖ := by
        rw [← mul_sub, abs_mul, ← inner_sub_left]
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (f - g) (D i).1) (abs_nonneg _)
      have h1 : |dloss ((D i).2 * inner ℝ f (D i).1) - dloss ((D i).2 * inner ℝ g (D i).1)| ≤
          c * (|(D i).2| * ‖f - g‖ * ‖(D i).1‖) :=
        hdl.trans (mul_le_mul_of_nonneg_left harg hc)
      have hx := (hD i).1
      have hy := (hD i).2
      have hysq : |(D i).2| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (D i).2]
      have hxsq : ‖(D i).1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (D i).1]
      calc |(D i).2| * |dloss ((D i).2 * inner ℝ f (D i).1) - dloss ((D i).2 * inner ℝ g (D i).1)| *
            ‖(D i).1‖
          ≤ |(D i).2| * (c * (|(D i).2| * ‖f - g‖ * ‖(D i).1‖)) * ‖(D i).1‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (norm_nonneg _)
        _ = c * ‖f - g‖ * (|(D i).2| ^ 2 * ‖(D i).1‖ ^ 2) := by ring
        _ ≤ c * ‖f - g‖ * (1 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hysq hxsq (sq_nonneg _) zero_le_one)
              (mul_nonneg hc (norm_nonneg _))
        _ = c * ‖f - g‖ := by ring
    have hsum_bd : ‖(1 / (n : ℝ)) • ∑ i : Fin n,
          ((D i).2 * (dloss ((D i).2 * inner ℝ f (D i).1) -
            dloss ((D i).2 * inner ℝ g (D i).1))) • (D i).1‖ ≤ c * ‖f - g‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn_pos)]
      calc 1 / (n : ℝ) * ‖∑ i : Fin n, _‖
          ≤ 1 / (n : ℝ) * ∑ i : Fin n, ‖_‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (one_div_nonneg.mpr hn_pos.le)
        _ ≤ 1 / (n : ℝ) * ∑ _i : Fin n, (c * ‖f - g‖) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm_bd i)
              (one_div_nonneg.mpr hn_pos.le)
        _ = 1 / (n : ℝ) * ((n : ℝ) * (c * ‖f - g‖)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = c * ‖f - g‖ := by field_simp [hn_pos.ne']
    have hmvt : ‖gradN f - gradN g‖ ≤ eta * ‖f - g‖ :=
      Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun x _ => (hHN x).hasFDerivWithinAt) (fun x _ => hhess_bd x)
        convex_univ (Set.mem_univ g) (Set.mem_univ f)
    have hreg_bd : ‖lam • (gradN f - gradN g)‖ ≤ lam * eta * ‖f - g‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
      calc lam * ‖gradN f - gradN g‖ ≤ lam * (eta * ‖f - g‖) :=
            mul_le_mul_of_nonneg_left hmvt hlam.le
        _ = lam * eta * ‖f - g‖ := by ring
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ c * ‖f - g‖ + lam * eta * ‖f - g‖ := add_le_add hsum_bd hreg_bd
      _ = (c + lam * eta) * ‖f - g‖ := by ring
  by_cases hd0 : d = 0
  · subst hd0
    have huniv_sub : {f : EuclideanSpace ℝ (Fin 0) |
        ermObj lam N loss D f ≤ ermObj lam N loss D fStar + bound} = Set.univ := by
      ext f; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, Subsingleton.elim f fStar]
      simp [bound]
    rw [huniv_sub, MeasureTheory.probReal_univ]; linarith
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    by_cases hdel1 : 1 < delta
    · exact le_trans (by linarith) MeasureTheory.measureReal_nonneg
    · push_neg at hdel1
      have hlog_nn : 0 ≤ Real.log ((d : ℝ) / delta) :=
        Real.log_nonneg (by rw [one_le_div hdelta]; exact hdel1.trans (by exact_mod_cast hd))
      set r : ℝ := (d : ℝ) * (1 / beta) * Real.log ((d : ℝ) / delta)
      have hsub : {f : EuclideanSpace ℝ (Fin d) | ‖f - fStar‖ < r} ⊆
          {f | ermObj lam N loss D f ≤ ermObj lam N loss D fStar + bound} := by
        intro f hf
        have hsm := smooth_quadratic_upper (fun x => ermObj_hasGradientAt lam hN hloss D x)
          hgrad_lip hfStar (f - fStar)
        rw [add_sub_cancel] at hsm
        have hlt_r : ‖f - fStar‖ < r := hf
        have hsq : ‖f - fStar‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (f - fStar)]
        have hr_eq : ((c + lam * eta) / 2) * r ^ 2 = bound := by
          dsimp only [r, beta, bound]
          field_simp [hn_pos.ne', hlam.ne', heps.ne']
        have hle : ((c + lam * eta) / 2) * ‖f - fStar‖ ^ 2 ≤ bound := by
          rw [← hr_eq]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
        change ermObj lam N loss D f ≤ ermObj lam N loss D fStar + bound
        linarith
      have hnorm_map : (outputPerturbMeasure d beta fStar).map (fun f => ‖f - fStar‖) =
          gammaMeasure d (1 / beta) := by
        have hm_add : Measurable (fun b : EuclideanSpace ℝ (Fin d) => b + fStar) :=
          (continuous_id.add continuous_const).measurable
        have hm_sub_norm : Measurable (fun f : EuclideanSpace ℝ (Fin d) => ‖f - fStar‖) :=
          continuous_norm.measurable.comp (continuous_id.sub continuous_const).measurable
        have hshift : (outputPerturbMeasure d beta fStar) =
            (outputPerturbMeasure d beta 0).map (fun b => b + fStar) := by
          ext S hS
          rw [MeasureTheory.Measure.map_apply hm_add hS]
          dsimp only [outputPerturbMeasure]
          rw [MeasureTheory.withDensity_apply _ hS,
            MeasureTheory.withDensity_apply _ (hm_add hS)]
          simp only [sub_zero]
          have htr := MeasureTheory.lintegral_sub_right_eq_self
            (fun f => S.indicator (fun x => ENNReal.ofReal (outputPerturbDensity d beta (x - fStar))) f)
            (-fStar) (μ := MeasureTheory.volume)
          rw [← MeasureTheory.lintegral_indicator hS, ← htr,
            ← MeasureTheory.lintegral_indicator (hm_add hS)]
          refine MeasureTheory.lintegral_congr fun b => ?_
          have hbf : b - -fStar = b + fStar := by abel
          by_cases hb : b + fStar ∈ S
          · rw [Set.indicator_of_mem (show b - -fStar ∈ S by rwa [hbf]),
              Set.indicator_of_mem (show b ∈ (fun x => x + fStar) ⁻¹' S from hb), hbf, add_sub_cancel_right]
          · rw [Set.indicator_of_notMem (show b - -fStar ∉ S by rwa [hbf]),
              Set.indicator_of_notMem (show b ∉ (fun x => x + fStar) ⁻¹' S from hb)]
        rw [hshift, MeasureTheory.Measure.map_map hm_sub_norm hm_add]
        have hcomp : ((fun f => ‖f - fStar‖) ∘ (fun b => b + fStar)) = fun b => ‖b‖ := by
          ext b; simp
        rw [hcomp]; exact outputPerturbMeasure_norm_eq_gamma hd hbeta_pos
      have hgam := (aux_prove_claim_9 d hd (1 / beta) delta (one_div_pos.mpr hbeta_pos) hdelta).2.2
      have hmeas_eq : (outputPerturbMeasure d beta fStar).real {f | ‖f - fStar‖ < r} =
          (gammaMeasure d (1 / beta)).real (Set.Iio r) := by
        have hm_sub_norm : Measurable (fun f : EuclideanSpace ℝ (Fin d) => ‖f - fStar‖) :=
          continuous_norm.measurable.comp (continuous_id.sub continuous_const).measurable
        rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, ← hnorm_map,
          MeasureTheory.Measure.map_apply (f := fun f => ‖f - fStar‖) hm_sub_norm measurableSet_Iio]
        rfl
      exact hgam.trans (by rw [← hmeas_eq]; exact MeasureTheory.measureReal_mono hsub)

-- ============================================================================
-- Section H: Block 5 - Self-contained Sridharan-SSS (2008) Fast Rate,
-- Theorem 3 (aux_claim_11), Theorem 4 (aux_claim_13), Corollary 5 (aux_claim_14),
-- Corollary 6 (aux_claim_15)
-- ============================================================================

-- 1. McDiarmid's bounded-differences inequality via induction + Mathlib Hoeffding

-- === MODULE: M07_Base.lean ===
lemma hasSubgaussianMGF_mcdiarmid {α : Type*} [MeasurableSpace α]
    (P : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure P] :
    ∀ (n : ℕ) (F : (Fin n → α) → ℝ) (c : ℝ), 0 ≤ c →
      Measurable F →
      (∃ M : ℝ, ∀ x, |F x| ≤ M) →
      (∀ (i : Fin n) (x : Fin n → α) (a : α), |F (Function.update x i a) - F x| ≤ c) →
      ProbabilityTheory.HasSubgaussianMGF
        (fun x => F x - ∫ y, F y ∂(MeasureTheory.Measure.pi (fun _ : Fin n => P)))
        (((n : ℝ) * (c / 2) ^ 2).toNNReal)
        (MeasureTheory.Measure.pi (fun _ : Fin n => P)) := by
  intro n
  induction n with
  | zero =>
    intro F c hc _ _ _
    have hconst : ∀ x y : Fin 0 → α, F x = F y := fun x y => congrArg F (Subsingleton.elim x y)
    have hsub : (fun x : Fin 0 → α =>
        F x - ∫ y, F y ∂(MeasureTheory.Measure.pi (fun _ : Fin 0 => P))) = fun _ => 0 := by
      ext x
      have heq : (fun y : Fin 0 → α => F y) = fun _ => F x := funext fun y => hconst y x
      rw [heq, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, sub_self]
    rw [hsub]
    simp only [Nat.cast_zero, zero_mul, Real.toNNReal_zero]
    exact ProbabilityTheory.HasSubgaussianMGF.zero
  | succ n ih =>
    intro F c hc hF_meas ⟨M, hM⟩ hdiff
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => P)
    let μs := MeasureTheory.Measure.pi (fun _ : Fin (n + 1) => P)
    haveI : MeasureTheory.IsProbabilityMeasure μn := inferInstance
    haveI : MeasureTheory.IsProbabilityMeasure μs := inferInstance
    have hF_int : MeasureTheory.Integrable F μs :=
      (MeasureTheory.integrable_const M).mono' hF_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hM x)
    have hne_a : Nonempty α := by
      by_contra h
      haveI : IsEmpty α := not_nonempty_iff.mp h
      have hu : P Set.univ = 1 := MeasureTheory.measure_univ
      rw [Set.eq_empty_of_isEmpty (Set.univ : Set α), MeasureTheory.measure_empty] at hu
      exact zero_ne_one hu
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) 0
    have hcons_meas : ∀ rest : Fin n → α, Measurable (fun x0 : α => Fin.cons (α := fun _ => α) x0 rest) := fun rest => by
      have heq : (fun x0 : α => Fin.cons (α := fun _ => α) x0 rest) = fun x0 => e.symm (x0, rest) := by
        ext x0 j; refine Fin.cases (by simp [e]) (fun k => by simp [e]) j
      rw [heq]
      exact e.symm.measurable.comp (measurable_id.prodMk measurable_const)
    have hcons_swap_meas : Measurable (fun p : (Fin n → α) × α => Fin.cons (α := fun _ => α) p.2 p.1) := by
      have heq : (fun p : (Fin n → α) × α => Fin.cons (α := fun _ => α) p.2 p.1) =
          fun p => e.symm (p.2, p.1) := by
        ext p j; refine Fin.cases (by simp [e]) (fun k => by simp [e]) j
      rw [heq]
      exact e.symm.measurable.comp measurable_swap
    let G : (Fin n → α) → ℝ := fun rest => ∫ x0, F (Fin.cons x0 rest) ∂P
    have hG_meas : Measurable G := by
      have hsm : MeasureTheory.StronglyMeasurable
          (Function.uncurry fun (rest : Fin n → α) (x0 : α) => F (Fin.cons (α := fun _ => α) x0 rest)) :=
        (hF_meas.comp hcons_swap_meas).stronglyMeasurable
      exact hsm.integral_prod_right.measurable
    have hG_bd : ∀ rest, |G rest| ≤ M := fun rest => by
      have hf0 : Measurable (fun x0 : α => F (Fin.cons x0 rest)) := hF_meas.comp (hcons_meas rest)
      calc |∫ x0, F (Fin.cons x0 rest) ∂P|
          ≤ ∫ x0, |F (Fin.cons x0 rest)| ∂P := by
            simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (fun x0 => F (Fin.cons x0 rest))
        _ ≤ ∫ _x0, M ∂P := MeasureTheory.integral_mono
            ((MeasureTheory.integrable_const M).mono' hf0.abs.aestronglyMeasurable
              (Filter.Eventually.of_forall fun x0 => by
                simpa [Real.norm_eq_abs, abs_abs] using hM (Fin.cons x0 rest)))
            (MeasureTheory.integrable_const M)
            (fun x0 => hM (Fin.cons x0 rest))
        _ = M := by simp [MeasureTheory.integral_const]
    have hG_diff : ∀ (i : Fin n) (rest : Fin n → α) (a : α),
        |G (Function.update rest i a) - G rest| ≤ c := by
      intro i rest a
      dsimp only [G]
      have h1 : MeasureTheory.Integrable (fun x0 => F (Fin.cons x0 (Function.update rest i a))) P :=
        (MeasureTheory.integrable_const M).mono'
          (hF_meas.comp (hcons_meas (Function.update rest i a))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x0 => by simpa [Real.norm_eq_abs] using hM _)
      have h2 : MeasureTheory.Integrable (fun x0 => F (Fin.cons x0 rest)) P :=
        (MeasureTheory.integrable_const M).mono'
          (hF_meas.comp (hcons_meas rest)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x0 => by simpa [Real.norm_eq_abs] using hM _)
      rw [← MeasureTheory.integral_sub h1 h2]
      calc |∫ x0, (F (Fin.cons x0 (Function.update rest i a)) - F (Fin.cons x0 rest)) ∂P|
          ≤ ∫ x0, |F (Fin.cons x0 (Function.update rest i a)) - F (Fin.cons x0 rest)| ∂P := by
            simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
              (fun x0 => F (Fin.cons x0 (Function.update rest i a)) - F (Fin.cons x0 rest))
        _ ≤ ∫ _x0, c ∂P := MeasureTheory.integral_mono (h1.sub h2).abs (MeasureTheory.integrable_const c)
            (fun x0 => by
              have hupd : Fin.cons (α := fun _ => α) x0 (Function.update rest i a) =
                  Function.update (Fin.cons (α := fun _ => α) x0 rest) i.succ a := by
                ext j; refine Fin.cases ?_ ?_ j
                · simp [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero i).symm]
                · intro k; by_cases hk : k = i
                  · subst hk; simp
                  · simp [Function.update, hk, Fin.succ_inj]
              rw [hupd]; exact hdiff i.succ (Fin.cons x0 rest) a)
        _ = c := by simp [MeasureTheory.integral_const]
    have hEF_eq : ∫ y, F y ∂μs = ∫ rest, G rest ∂μn := by
      have h1 := hmp.symm.integral_comp' (g := F)
      rw [← h1, MeasureTheory.integral_prod_symm (f := fun p : α × (Fin n → α) => F (e.symm p))]
      · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun rest =>
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x0 =>
            congrArg F (funext fun j => Fin.cases (by simp [e]) (fun k => by simp [e]) j)))
      · exact hmp.symm.integrable_comp_of_integrable hF_int
    have hEM : |∫ y, F y ∂μs| ≤ M := by
      rw [hEF_eq]
      calc |∫ rest, G rest ∂μn| ≤ ∫ rest, |G rest| ∂μn := by
            simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm G
        _ ≤ ∫ _rest, M ∂μn := MeasureTheory.integral_mono
            ((MeasureTheory.integrable_const M).mono' hG_meas.abs.aestronglyMeasurable
              (Filter.Eventually.of_forall fun r => by simpa [Real.norm_eq_abs, abs_abs] using hG_bd r))
            (MeasureTheory.integrable_const M) hG_bd
        _ = M := by simp [MeasureTheory.integral_const]
    have hih := ih G c hc hG_meas ⟨M, hG_bd⟩ hG_diff
    have hexp_bd : ∀ (t : ℝ) (x : Fin (n + 1) → α),
        |Real.exp (t * (F x - ∫ y, F y ∂μs))| ≤ Real.exp (|t| * (2 * M)) := fun t x => by
      rw [abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_exp.mpr
      calc t * (F x - ∫ y, F y ∂μs) ≤ |t * (F x - ∫ y, F y ∂μs)| := le_abs_self _
        _ = |t| * |F x - ∫ y, F y ∂μs| := abs_mul _ _
        _ ≤ |t| * (|F x| + |∫ y, F y ∂μs|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
        _ ≤ |t| * (M + M) := mul_le_mul_of_nonneg_left (add_le_add (hM x) hEM) (abs_nonneg _)
        _ = |t| * (2 * M) := by ring
    have hexp_int : ∀ t : ℝ, MeasureTheory.Integrable (fun x => Real.exp (t * (F x - ∫ y, F y ∂μs))) μs := fun t =>
      (MeasureTheory.integrable_const (Real.exp (|t| * (2 * M)))).mono'
        (Real.continuous_exp.measurable.comp (measurable_const.mul (hF_meas.sub measurable_const))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hexp_bd t x)
    refine ⟨fun t => hexp_int t, fun t => ?_⟩
    rw [ProbabilityTheory.mgf]
    have h1 := hmp.symm.integral_comp' (g := fun x => Real.exp (t * (F x - ∫ y, F y ∂μs)))
    rw [← h1, MeasureTheory.integral_prod_symm
      (f := fun p : α × (Fin n → α) => Real.exp (t * (F (e.symm p) - ∫ y, F y ∂μs)))]
    · have heq_goal : (∫ rest, ∫ x0, Real.exp (t * (F (e.symm (x0, rest)) - ∫ y, F y ∂μs)) ∂P ∂μn) =
          ∫ rest, ∫ x0, Real.exp (t * (F (Fin.cons x0 rest) - ∫ y, F y ∂μs)) ∂P ∂μn :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun rest =>
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x0 =>
            congrArg (fun z => Real.exp (t * (F z - ∫ y, F y ∂μs)))
              (funext fun j => Fin.cases (by simp [e]) (fun k => by simp [e]) j)))
      rw [heq_goal]
      have hinner : ∀ rest : Fin n → α,
          ∫ x0, Real.exp (t * (F (Fin.cons x0 rest) - ∫ y, F y ∂μs)) ∂P ≤
            Real.exp (t * (G rest - ∫ y, G y ∂μn)) * Real.exp (((c / 2) ^ 2) * t ^ 2 / 2) := by
        intro rest
        have hsplit : ∀ x0 : α,
            Real.exp (t * (F (Fin.cons x0 rest) - ∫ y, F y ∂μs)) =
            Real.exp (t * (G rest - ∫ y, G y ∂μn)) *
              Real.exp (t * (F (Fin.cons x0 rest) - G rest)) := by
          intro x0; rw [← Real.exp_add, hEF_eq]; congr 1; ring
        simp_rw [hsplit]
        rw [MeasureTheory.integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        let lo : ℝ := sInf (Set.range (fun x0 : α => F (Fin.cons x0 rest)))
        have hbdd_lo : BddBelow (Set.range (fun x0 : α => F (Fin.cons x0 rest))) :=
          ⟨-M, by rintro _ ⟨x0, rfl⟩; linarith [(abs_le.mp (hM (Fin.cons x0 rest))).1]⟩
        have hmem : ∀ᵐ x0 ∂P, F (Fin.cons x0 rest) ∈ Set.Icc lo (lo + c) :=
          Filter.Eventually.of_forall fun x0 => by
            refine ⟨csInf_le hbdd_lo ⟨x0, rfl⟩, ?_⟩
            have hle : F (Fin.cons x0 rest) - c ≤ lo := by
              refine le_csInf (Set.range_nonempty _) ?_
              rintro _ ⟨y0, rfl⟩
              have hd := hdiff 0 (Fin.cons x0 rest) y0
              have hupd : Function.update (Fin.cons (α := fun _ => α) x0 rest) 0 y0 =
                  Fin.cons (α := fun _ => α) y0 rest := by
                ext j; refine Fin.cases (by simp) (fun k => by simp) j
              rw [hupd] at hd
              linarith [(abs_le.mp hd).1]
            linarith
        have hhoeff := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
          (hF_meas.comp (hcons_meas rest)).aemeasurable hmem
        have hmgf := hhoeff.mgf_le t
        rw [ProbabilityTheory.mgf] at hmgf
        have hpar : (((‖(lo + c) - lo‖₊ / 2) ^ 2 : NNReal) : ℝ) = (c / 2) ^ 2 := by
          push_cast
          simp only [add_sub_cancel_left, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hc]
        rw [hpar] at hmgf
        exact hmgf
      have hL_int : MeasureTheory.Integrable
          (fun rest : Fin n → α => ∫ x0, Real.exp (t * (F (Fin.cons x0 rest) - ∫ y, F y ∂μs)) ∂P) μn := by
        refine (MeasureTheory.integrable_const (Real.exp (|t| * (2 * M)))).mono' ?_ ?_
        · have hsm : MeasureTheory.StronglyMeasurable
              (Function.uncurry fun (rest : Fin n → α) (x0 : α) =>
                Real.exp (t * (F (Fin.cons (α := fun _ => α) x0 rest) - ∫ y, F y ∂μs))) :=
            (Real.continuous_exp.measurable.comp (measurable_const.mul
              ((hF_meas.comp hcons_swap_meas).sub measurable_const))).stronglyMeasurable
          exact hsm.integral_prod_right.aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun rest => ?_
          rw [Real.norm_eq_abs]
          have hfm : Measurable (fun x0 : α => Real.exp (t * (F (Fin.cons x0 rest) - ∫ y, F y ∂μs))) :=
            Real.continuous_exp.measurable.comp (measurable_const.mul ((hF_meas.comp (hcons_meas rest)).sub measurable_const))
          have hfi : MeasureTheory.Integrable (fun x0 : α => |Real.exp (t * (F (Fin.cons x0 rest) - ∫ y, F y ∂μs))|) P :=
            (MeasureTheory.integrable_const (Real.exp (|t| * (2 * M)))).mono' hfm.abs.aestronglyMeasurable
              (Filter.Eventually.of_forall fun x0 => by simpa [Real.norm_eq_abs, abs_abs] using hexp_bd t (Fin.cons x0 rest))
          calc |∫ x0, Real.exp (t * (F (Fin.cons x0 rest) - ∫ y, F y ∂μs)) ∂P|
              ≤ ∫ x0, |Real.exp (t * (F (Fin.cons x0 rest) - ∫ y, F y ∂μs))| ∂P := by
                simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
                  (fun x0 => Real.exp (t * (F (Fin.cons x0 rest) - ∫ y, F y ∂μs)))
            _ ≤ ∫ _x0, Real.exp (|t| * (2 * M)) ∂P :=
                MeasureTheory.integral_mono hfi (MeasureTheory.integrable_const _) (fun x0 => hexp_bd t _)
            _ = Real.exp (|t| * (2 * M)) := by simp [MeasureTheory.integral_const]
      have hstep1 := MeasureTheory.integral_mono hL_int ((hih.integrable_exp_mul t).mul_const _) hinner
      rw [MeasureTheory.integral_mul_const] at hstep1
      have hstep2 : ∫ rest, Real.exp (t * (G rest - ∫ y, G y ∂μn)) ∂μn ≤
          Real.exp ((n : ℝ) * (c / 2) ^ 2 * t ^ 2 / 2) := by
        have hm := hih.mgf_le t
        rw [ProbabilityTheory.mgf, Real.coe_toNNReal _ (by positivity)] at hm
        exact hm
      have hvar_eq : (((((n + 1 : ℕ) : ℝ) * (c / 2) ^ 2).toNNReal : ℝ) * t ^ 2 / 2) =
          (n : ℝ) * (c / 2) ^ 2 * t ^ 2 / 2 + ((c / 2) ^ 2) * t ^ 2 / 2 := by
        rw [Real.coe_toNNReal _ (by positivity)]; push_cast; ring
      have hmul : (∫ rest, Real.exp (t * (G rest - ∫ y, G y ∂μn)) ∂μn) *
            Real.exp (((c / 2) ^ 2) * t ^ 2 / 2) ≤
          Real.exp (((((n + 1 : ℕ) : ℝ) * (c / 2) ^ 2).toNNReal : ℝ) * t ^ 2 / 2) := by
        have hm := mul_le_mul_of_nonneg_right hstep2 (Real.exp_pos (((c / 2) ^ 2) * t ^ 2 / 2)).le
        rwa [← Real.exp_add, ← hvar_eq] at hm
      have hres := le_trans hstep1 hmul
      exact hres
    · exact hmp.symm.integrable_comp_of_integrable (hexp_int t)

-- 2. Finite Ledoux-Talagrand contraction lemma (induction on n)
lemma rademacher_contraction {ι : Type*} (T : Finset ι) (hT : T.Nonempty) :
    ∀ (n : ℕ) (a : ι → Fin n → ℝ) (φ : Fin n → ℝ → ℝ),
      (∀ i x y, |φ i x - φ i y| ≤ |x - y|) →
      ∑ σ : Fin n → Bool, T.sup' hT (fun t => ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * φ i (a t i)) ≤
      ∑ σ : Fin n → Bool, T.sup' hT (fun t => ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * a t i) := by
  intro n
  induction n with
  | zero =>
    intro a φ _
    simp
  | succ n ih =>
    intro a φ hlip
    let sgn (b : Bool) : ℝ := if b then 1 else -1
    have hsplit : ∀ (m : ℕ) (f : (Fin (m + 1) → Bool) → ℝ),
        ∑ σ : Fin (m + 1) → Bool, f σ =
        ∑ τ : Fin m → Bool, (f (Fin.cons true τ) + f (Fin.cons false τ)) := by
      intro m f
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Bool) 0).toEquiv
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      simp [e, Finset.sum_add_distrib, add_comm]
    rw [hsplit n, hsplit n]
    -- Fix τ : Fin n → Bool, apply the 2-element contraction inequality
    have hstep : ∀ τ : Fin n → Bool,
        let A (t : ι) : ℝ := ∑ i : Fin n, sgn (τ i) * φ i.succ (a t i.succ)
        T.sup' hT (fun t => A t + φ 0 (a t 0)) + T.sup' hT (fun t => A t - φ 0 (a t 0)) ≤
        T.sup' hT (fun t => A t + a t 0) + T.sup' hT (fun t => A t - a t 0) := by
      intro τ A
      obtain ⟨t1, ht1, hmax1⟩ := Finset.exists_mem_eq_sup' hT (fun t => A t + φ 0 (a t 0))
      obtain ⟨t2, ht2, hmax2⟩ := Finset.exists_mem_eq_sup' hT (fun t => A t - φ 0 (a t 0))
      rw [hmax1, hmax2]
      have h1 : A t1 + φ 0 (a t1 0) + (A t2 - φ 0 (a t2 0)) ≤
          A t1 + A t2 + |a t1 0 - a t2 0| := by
        linarith [(abs_le.mp (hlip 0 (a t1 0) (a t2 0))).2]
      have hcases : A t1 + A t2 + |a t1 0 - a t2 0| ≤
          T.sup' hT (fun t => A t + a t 0) + T.sup' hT (fun t => A t - a t 0) := by
        by_cases hle : a t2 0 ≤ a t1 0
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          have hp := Finset.le_sup' (fun t => A t + a t 0) ht1
          have hm := Finset.le_sup' (fun t => A t - a t 0) ht2
          linarith
        · push_neg at hle
          rw [abs_of_neg (sub_neg.mpr hle)]
          have hp := Finset.le_sup' (fun t => A t + a t 0) ht2
          have hm := Finset.le_sup' (fun t => A t - a t 0) ht1
          linarith
      linarith
    have h1 : ∑ τ : Fin n → Bool,
          (T.sup' hT (fun t => ∑ i : Fin (n + 1), sgn (Fin.cons (α := fun _ => Bool) true τ i) * φ i (a t i)) +
           T.sup' hT (fun t => ∑ i : Fin (n + 1), sgn (Fin.cons (α := fun _ => Bool) false τ i) * φ i (a t i))) ≤
        ∑ τ : Fin n → Bool,
          (T.sup' hT (fun t => (∑ i : Fin n, sgn (τ i) * φ i.succ (a t i.succ)) + a t 0) +
           T.sup' hT (fun t => (∑ i : Fin n, sgn (τ i) * φ i.succ (a t i.succ)) - a t 0)) := by
      refine Finset.sum_le_sum fun τ _ => ?_
      have h := hstep τ
      convert h using 2
      · congr 1; ext t; rw [Fin.sum_univ_succ]; simp [sgn, add_comm]
      · congr 1; ext t; rw [Fin.sum_univ_succ]; simp [sgn, sub_eq_add_neg, add_comm]
    -- Apply IH to the remaining n coordinates for each choice of b ∈ {true, false}
    have hih_b : ∀ b : Bool,
        ∑ τ : Fin n → Bool,
          T.sup' hT (fun t => (∑ i : Fin n, sgn (τ i) * φ i.succ (a t i.succ)) + sgn b * a t 0) ≤
        ∑ τ : Fin n → Bool,
          T.sup' hT (fun t => (∑ i : Fin n, sgn (τ i) * a t i.succ) + sgn b * a t 0) := by
      intro b
      -- Embed T into T × Unit? No, lift `a t 0` as a constant shift via `ι' = ι` with extra coordinate!
      -- Simply apply ih with shifted `φ'`? No, `sgn b * a t 0` doesn't depend on τ!
      -- Use a clean helper: generalize rademacher_contraction with an extra baseline `base : ι → ℝ`!
      have hgen : ∀ (m : ℕ) (base : ι → ℝ) (a' : ι → Fin m → ℝ) (φ' : Fin m → ℝ → ℝ),
          (∀ i x y, |φ' i x - φ' i y| ≤ |x - y|) →
          ∑ τ : Fin m → Bool, T.sup' hT (fun t => base t + ∑ i : Fin m, sgn (τ i) * φ' i (a' t i)) ≤
          ∑ τ : Fin m → Bool, T.sup' hT (fun t => base t + ∑ i : Fin m, sgn (τ i) * a' t i) := by
        intro m
        induction m with
        | zero => intro base _ _ _; simp
        | succ m ihm =>
          intro base a' φ' hl'
          rw [hsplit m, hsplit m]
          have hst : ∀ τ : Fin m → Bool,
              let A (t : ι) : ℝ := (base t) + ∑ i : Fin m, sgn (τ i) * φ' i.succ (a' t i.succ)
              T.sup' hT (fun t => A t + φ' 0 (a' t 0)) + T.sup' hT (fun t => A t - φ' 0 (a' t 0)) ≤
              T.sup' hT (fun t => A t + a' t 0) + T.sup' hT (fun t => A t - a' t 0) := by
            intro τ A
            obtain ⟨t1, ht1, hmax1⟩ := Finset.exists_mem_eq_sup' hT (fun t => A t + φ' 0 (a' t 0))
            obtain ⟨t2, ht2, hmax2⟩ := Finset.exists_mem_eq_sup' hT (fun t => A t - φ' 0 (a' t 0))
            rw [hmax1, hmax2]
            have hl0 := (abs_le.mp (hl' 0 (a' t1 0) (a' t2 0))).2
            by_cases hle : a' t2 0 ≤ a' t1 0
            · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hl0
              linarith [Finset.le_sup' (fun t => A t + a' t 0) ht1,
                Finset.le_sup' (fun t => A t - a' t 0) ht2]
            · push_neg at hle
              rw [abs_of_neg (sub_neg.mpr hle)] at hl0
              linarith [Finset.le_sup' (fun t => A t + a' t 0) ht2,
                Finset.le_sup' (fun t => A t - a' t 0) ht1]
          have hsum1 : ∑ τ : Fin m → Bool,
                (T.sup' hT (fun t => base t + ∑ i : Fin (m + 1), sgn (Fin.cons (α := fun _ => Bool) true τ i) * φ' i (a' t i)) +
                 T.sup' hT (fun t => base t + ∑ i : Fin (m + 1), sgn (Fin.cons (α := fun _ => Bool) false τ i) * φ' i (a' t i))) ≤
              ∑ τ : Fin m → Bool,
                (T.sup' hT (fun t => (base t + a' t 0) + ∑ i : Fin m, sgn (τ i) * φ' i.succ (a' t i.succ)) +
                 T.sup' hT (fun t => (base t - a' t 0) + ∑ i : Fin m, sgn (τ i) * φ' i.succ (a' t i.succ))) := by
            refine Finset.sum_le_sum fun τ _ => ?_
            have := hst τ
            convert this using 2
            · congr 1; ext t; rw [Fin.sum_univ_succ]; simp [sgn]; ring
            · congr 1; ext t; rw [Fin.sum_univ_succ]; simp [sgn]; ring
            · congr 1; ext t; ring
            · congr 1; ext t; ring
          have hih1 := ihm (fun t => base t + a' t 0) (fun t i => a' t i.succ) (fun i => φ' i.succ)
            (fun i => hl' i.succ)
          have hih2 := ihm (fun t => base t - a' t 0) (fun t i => a' t i.succ) (fun i => φ' i.succ)
            (fun i => hl' i.succ)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum1
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          have hL_eq : ∑ τ : Fin m → Bool,
                T.sup' hT (fun t => base t + ∑ i : Fin (m + 1), sgn (Fin.cons (α := fun _ => Bool) true τ i) * φ' i (a' t i)) +
              ∑ τ : Fin m → Bool,
                T.sup' hT (fun t => base t + ∑ i : Fin (m + 1), sgn (Fin.cons (α := fun _ => Bool) false τ i) * φ' i (a' t i)) ≤
              ∑ τ : Fin m → Bool,
                T.sup' hT (fun t => (base t + a' t 0) + ∑ i : Fin m, sgn (τ i) * a' t i.succ) +
              ∑ τ : Fin m → Bool,
                T.sup' hT (fun t => (base t - a' t 0) + ∑ i : Fin m, sgn (τ i) * a' t i.succ) :=
            hsum1.trans (add_le_add (by convert hih1) (by convert hih2))
          refine hL_eq.trans (le_of_eq ?_)
          congr 1
          · exact Finset.sum_congr rfl fun τ _ => Finset.sup'_congr hT rfl fun t _ => by
              rw [Fin.sum_univ_succ]; simp [sgn]; ring
          · exact Finset.sum_congr rfl fun τ _ => Finset.sup'_congr hT rfl fun t _ => by
              rw [Fin.sum_univ_succ]; simp [sgn]; ring
      have h := hgen n (fun t => sgn b * a t 0) (fun t i => a t i.succ) (fun i => φ i.succ) (fun i => hlip i.succ)
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun τ _ => Finset.sup'_congr hT rfl fun t _ => by ring))
        (h.trans (le_of_eq (Finset.sum_congr rfl fun τ _ => Finset.sup'_congr hT rfl fun t _ => by ring)))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have ht : ∑ τ : Fin n → Bool,
          T.sup' hT (fun t => (∑ i : Fin n, sgn (τ i) * φ i.succ (a t i.succ)) + a t 0) ≤
        ∑ τ : Fin n → Bool,
          T.sup' hT (fun t => (∑ i : Fin n, sgn (τ i) * a t i.succ) + a t 0) := by
      simpa [sgn] using hih_b true
    have hf : ∑ τ : Fin n → Bool,
          T.sup' hT (fun t => (∑ i : Fin n, sgn (τ i) * φ i.succ (a t i.succ)) - a t 0) ≤
        ∑ τ : Fin n → Bool,
          T.sup' hT (fun t => (∑ i : Fin n, sgn (τ i) * a t i.succ) - a t 0) := by
      simpa [sgn, sub_eq_add_neg] using hih_b false
    refine (h1.trans (add_le_add (by convert ht) (by convert hf))).trans (le_of_eq ?_)
    congr 1
    · exact Finset.sum_congr rfl fun τ _ => Finset.sup'_congr hT rfl fun t _ => by
        rw [Fin.sum_univ_succ]; simp [sgn, add_comm]
    · exact Finset.sum_congr rfl fun τ _ => Finset.sup'_congr hT rfl fun t _ => by
        rw [Fin.sum_univ_succ]; simp [sgn, sub_eq_add_neg, add_comm]

-- 3. Rademacher complexity bound on ball B(f0, r) with 1-Lipschitz loss
lemma rademacher_ball_bound {d n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r)
    {loss dloss : ℝ → ℝ}
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (hlip : ∀ z, |dloss z| ≤ 1)
    (f0 : EuclideanSpace ℝ (Fin d))
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty)
    (hball : ∀ f ∈ T, ‖f - f0‖ ≤ r)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (hD : validDataset D) :
    (1 / (2 : ℝ) ^ n) *
      ∑ σ : Fin n → Bool,
        T.sup' hT (fun f =>
          (1 / (n : ℝ)) * ∑ i : Fin n,
            (if σ i then (1 : ℝ) else -1) *
              (loss ((D i).2 * inner ℝ f (D i).1) - loss ((D i).2 * inner ℝ f0 (D i).1))) ≤
    r / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hloss_lip : ∀ z1 z2 : ℝ, |loss z1 - loss z2| ≤ |z1 - z2| := by
    intro z1 z2
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hloss z).differentiableAt)
      (fun z _ => by rw [(hloss z).deriv, Real.norm_eq_abs]; exact hlip z)
      convex_univ (Set.mem_univ z2) (Set.mem_univ z1)
    simpa [Real.norm_eq_abs] using hmvt
  let a : EuclideanSpace ℝ (Fin d) → Fin n → ℝ :=
    fun f i => (D i).2 * inner ℝ (f - f0) (D i).1
  let φ : Fin n → ℝ → ℝ :=
    fun i t => loss (t + (D i).2 * inner ℝ f0 (D i).1) - loss ((D i).2 * inner ℝ f0 (D i).1)
  have hφ_lip : ∀ i x y, |φ i x - φ i y| ≤ |x - y| := fun i x y => by
    dsimp only [φ]
    rw [show (loss (x + _) - loss _) - (loss (y + _) - loss _) = loss (x + _) - loss (y + _) by ring]
    exact (hloss_lip _ _).trans (by simp)
  have hmul_sup' : ∀ (c : ℝ), 0 ≤ c → ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
      c * T.sup' hT f = T.sup' hT (fun x => c * f x) := fun c hc f => by
    apply le_antisymm
    · obtain ⟨x0, hx0, hmax⟩ := Finset.exists_mem_eq_sup' hT f
      rw [hmax]; exact Finset.le_sup' (fun x => c * f x) hx0
    · exact Finset.sup'_le hT _ fun x hx => mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) hc
  have hscale : ∀ σ : Fin n → Bool,
      T.sup' hT (fun f => (1 / (n : ℝ)) * ∑ i : Fin n,
        (if σ i then (1 : ℝ) else -1) *
          (loss ((D i).2 * inner ℝ f (D i).1) - loss ((D i).2 * inner ℝ f0 (D i).1))) =
      (1 / (n : ℝ)) * T.sup' hT (fun f => ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * φ i (a f i)) := by
    intro σ
    rw [hmul_sup' (1 / (n : ℝ)) (one_div_nonneg.mpr hn_pos.le)]
    refine Finset.sup'_congr hT rfl fun f _ => ?_
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; dsimp only [φ, a]
    have : (D i).2 * inner ℝ (f - f0) (D i).1 + (D i).2 * inner ℝ f0 (D i).1 =
        (D i).2 * inner ℝ f (D i).1 := by rw [inner_sub_left]; ring
    rw [this]
  simp_rw [hscale, ← Finset.mul_sum]
  have hcont := rademacher_contraction T hT n a φ hφ_lip
  have hlin_bd : ∀ σ : Fin n → Bool,
      T.sup' hT (fun f => ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * a f i) ≤
      r * ‖∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * (D i).2) • (D i).1‖ := by
    intro σ
    refine Finset.sup'_le hT _ fun f hf => ?_
    have heq : ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * a f i =
        inner ℝ (f - f0) (∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * (D i).2) • (D i).1) := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right]; dsimp only [a]; ring
    rw [heq]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hball f hf) (norm_nonneg _))
  have hsum_norm : ∑ σ : Fin n → Bool,
        ‖∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * (D i).2) • (D i).1‖ ≤
      (2 : ℝ) ^ n * Real.sqrt (n : ℝ) := by
    let u (i : Fin n) : EuclideanSpace ℝ (Fin d) := (D i).2 • (D i).1
    have hu_le : ∀ i : Fin n, ‖u i‖ ≤ 1 := fun i => by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hD i).2 (hD i).1 (norm_nonneg _) zero_le_one).trans (by norm_num)
    have hrew : ∀ σ : Fin n → Bool,
        ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * (D i).2) • (D i).1 =
        ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) • u i := fun σ =>
      Finset.sum_congr rfl fun i _ => by dsimp only [u]; rw [smul_smul]
    simp_rw [hrew]
    -- Cauchy-Schwarz over Fin n → Bool (card = 2^n)
    have hcs : (∑ σ : Fin n → Bool, ‖∑ i : Fin n, (if σ i then (1 : ℝ) else -1) • u i‖) ^ 2 ≤
        (2 : ℝ) ^ n * ∑ σ : Fin n → Bool, ‖∑ i : Fin n, (if σ i then (1 : ℝ) else -1) • u i‖ ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n → Bool)))
        (f := fun σ => ‖∑ i : Fin n, (if σ i then (1 : ℝ) else -1) • u i‖)
      have hc : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
        simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rwa [hc] at h
    have horth : ∑ σ : Fin n → Bool, ‖∑ i : Fin n, (if σ i then (1 : ℝ) else -1) • u i‖ ^ 2 =
        (2 : ℝ) ^ n * ∑ i : Fin n, ‖u i‖ ^ 2 := by
      have hexp : ∀ σ : Fin n → Bool,
          ‖∑ i : Fin n, (if σ i then (1 : ℝ) else -1) • u i‖ ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n,
            ((if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)) * inner ℝ (u i) (u j) := by
        intro σ
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hswap : ∑ i : Fin n, ∑ σ : Fin n → Bool, ∑ j : Fin n,
            ((if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)) * inner ℝ (u i) (u j) =
          ∑ i : Fin n, ∑ j : Fin n,
            (∑ σ : Fin n → Bool, (if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)) *
              inner ℝ (u i) (u j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · have hdiag : ∑ σ : Fin n → Bool,
            (if σ i then (1 : ℝ) else -1) * (if σ i then (1 : ℝ) else -1) = (2 : ℝ) ^ n := by
          have h1 : ∀ σ : Fin n → Bool,
              (if σ i then (1 : ℝ) else -1) * (if σ i then (1 : ℝ) else -1) = 1 := fun σ => by
            cases σ i <;> norm_num
          simp_rw [h1]
          simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [hdiag, real_inner_self_eq_norm_sq]
      · intro j _ hji
        have hoff : ∑ σ : Fin n → Bool,
            (if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1) = 0 := by
          let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
            { toFun := fun σ => Function.update σ i (!(σ i))
              invFun := fun σ => Function.update σ i (!(σ i))
              left_inv := fun σ => by ext k; by_cases h : k = i <;> simp [Function.update, h]
              right_inv := fun σ => by ext k; by_cases h : k = i <;> simp [Function.update, h] }
          have hneg : ∑ σ : Fin n → Bool,
                (if flip σ i then (1 : ℝ) else -1) * (if flip σ j then (1 : ℝ) else -1) =
              -(∑ σ : Fin n → Bool, (if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun σ _ => ?_
            have h1 : flip σ i = !(σ i) := by simp [flip]
            have h2 : flip σ j = σ j := by simp [flip, hji]
            rw [h1, h2]; cases σ i <;> cases σ j <;> norm_num
          have hsame := Equiv.sum_comp flip (fun σ => (if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1))
          linarith
        rw [hoff, zero_mul]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hnorm_sum_le : ∑ i : Fin n, ‖u i‖ ^ 2 ≤ (n : ℝ) := by
      calc ∑ i : Fin n, ‖u i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => by nlinarith [hu_le i, norm_nonneg (u i)]
        _ = (n : ℝ) := by simp
    have hsq_le : (∑ σ : Fin n → Bool, ‖∑ i : Fin n, (if σ i then (1 : ℝ) else -1) • u i‖) ^ 2 ≤
        ((2 : ℝ) ^ n * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      calc _ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n * ∑ i : Fin n, ‖u i‖ ^ 2) := by rwa [horth] at hcs
        _ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ n * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_sum_le (by positivity)) (by positivity)
        _ = ((2 : ℝ) ^ n) ^ 2 * (n : ℝ) := by ring
    have hnn_L : 0 ≤ ∑ σ : Fin n → Bool, ‖∑ i : Fin n, (if σ i then (1 : ℝ) else -1) • u i‖ :=
      Finset.sum_nonneg fun σ _ => norm_nonneg _
    have hnn_R : 0 ≤ (2 : ℝ) ^ n * Real.sqrt (n : ℝ) := by positivity
    nlinarith
  calc (1 / (2 : ℝ) ^ n) * ((1 / (n : ℝ)) * ∑ σ, T.sup' hT (fun f => ∑ i, _))
      ≤ (1 / (2 : ℝ) ^ n) * ((1 / (n : ℝ)) * ∑ σ, T.sup' hT (fun f => ∑ i, _ * a f i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcont (by positivity)) (by positivity)
    _ ≤ (1 / (2 : ℝ) ^ n) * ((1 / (n : ℝ)) * ∑ σ, r * ‖_‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hlin_bd σ)
          (by positivity)) (by positivity)
    _ = (1 / (2 : ℝ) ^ n) * ((1 / (n : ℝ)) * (r * ∑ σ, ‖_‖)) := by rw [← Finset.mul_sum]
    _ ≤ (1 / (2 : ℝ) ^ n) * ((1 / (n : ℝ)) * (r * ((2 : ℝ) ^ n * Real.sqrt (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_norm hr)
          (by positivity)) (by positivity)
    _ = r / Real.sqrt (n : ℝ) := by
        have hs : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have h2n : (2 : ℝ) ^ n ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2) n).ne'
        field_simp [h2n, hn_pos.ne', hsn]
        nlinarith

lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using MeasureTheory.integrable_zero α ℝ μ
  | insert a s ha ih =>
    have hstep : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hstep : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hstep, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

lemma measurePreserving_zip_pi {α : Type*} [MeasurableSpace α]
    (P : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure P] (n : ℕ) :
    let zip : ((Fin n → α) × (Fin n → α)) ≃ᵐ (Fin n → α × α) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun q => (fun i => (q i).1, fun i => (q i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => funext fun _ => rfl
        measurable_toFun := measurable_pi_iff.mpr fun i =>
          ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
        measurable_invFun := (measurable_pi_iff.mpr fun i =>
            measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_pi_iff.mpr fun i =>
            measurable_snd.comp (measurable_pi_apply i)) }
    MeasureTheory.MeasurePreserving zip
      ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (MeasureTheory.Measure.pi (fun _ : Fin n => P)))
      (MeasureTheory.Measure.pi (fun _ : Fin n => P.prod P)) := by
  intro zip
  refine ⟨zip.measurable, ?_⟩
  refine (MeasureTheory.Measure.pi_eq fun s hs => ?_).symm
  rw [MeasureTheory.Measure.map_apply zip.measurable (MeasurableSet.univ_pi hs)]
  have hind : ∀ (m : ℕ) (t : Fin m → Set (α × α)),
      (∀ i, MeasurableSet (t i)) →
      ((MeasureTheory.Measure.pi (fun _ : Fin m => P)).prod (MeasureTheory.Measure.pi (fun _ : Fin m => P)))
        {p : (Fin m → α) × (Fin m → α) | ∀ i : Fin m, (p.1 i, p.2 i) ∈ t i} =
      ∏ i : Fin m, (P.prod P) (t i) := by
    intro m
    induction m with
    | zero => intro t _; simp
    | succ m ihm =>
      intro t ht
      let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) 0
      have hm0 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => P) 0
      have hmp_prod := hm0.prod hm0
      have hsub_meas : MeasurableSet {q : (Fin m → α) × (Fin m → α) | ∀ i, (q.1 i, q.2 i) ∈ t i.succ} := by
        have heq_set : {q : (Fin m → α) × (Fin m → α) | ∀ i, (q.1 i, q.2 i) ∈ t i.succ} =
            ⋂ i : Fin m, (fun q : (Fin m → α) × (Fin m → α) => (q.1 i, q.2 i)) ⁻¹' t i.succ := by
          ext q; simp
        rw [heq_set]
        exact MeasurableSet.iInter fun i => by
          have hmi : Measurable (fun q : (Fin m → α) × (Fin m → α) => (q.1 i, q.2 i)) :=
            ((measurable_pi_apply i).comp measurable_fst).prodMk
              ((measurable_pi_apply i).comp measurable_snd)
          exact hmi (ht i.succ)
      have hrew : {p : (Fin (m + 1) → α) × (Fin (m + 1) → α) | ∀ i, (p.1 i, p.2 i) ∈ t i} =
          (Prod.map e0 e0) ⁻¹' {q : (α × (Fin m → α)) × (α × (Fin m → α)) |
            (q.1.1, q.2.1) ∈ t 0 ∧ ∀ i, (q.1.2 i, q.2.2 i) ∈ t i.succ} := by
        ext ⟨x, y⟩
        simp only [Set.mem_setOf_eq, Set.mem_preimage, Prod.map_apply, e0,
          MeasurableEquiv.piFinSuccAbove_apply, Fin.forall_fin_succ, Fin.succAbove_zero]
        rfl
      have hprod_meas : MeasurableSet {q : (α × (Fin m → α)) × (α × (Fin m → α)) |
          (q.1.1, q.2.1) ∈ t 0 ∧ ∀ i, (q.1.2 i, q.2.2 i) ∈ t i.succ} :=
        (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)) (ht 0)).inter
          (((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) hsub_meas)
      rw [hrew, hmp_prod.measure_preimage hprod_meas.nullMeasurableSet,
        MeasureTheory.Measure.prod_apply hprod_meas]
      have hinner : ∀ x0 : α × (Fin m → α),
          (P.prod (MeasureTheory.Measure.pi (fun _ : Fin m => P)))
            (Prod.mk x0 ⁻¹' {q | (q.1.1, q.2.1) ∈ t 0 ∧ ∀ i, (q.1.2 i, q.2.2 i) ∈ t i.succ}) =
          (∫⁻ y0, (t 0).indicator (fun _ => (1 : ENNReal)) (x0.1, y0) ∂P) *
          (∫⁻ y', ({q : (Fin m → α) × (Fin m → α) | ∀ i, (q.1 i, q.2 i) ∈ t i.succ}).indicator
            (fun _ => (1 : ENNReal)) (x0.2, y') ∂(MeasureTheory.Measure.pi (fun _ : Fin m => P))) := by
        intro ⟨a0, a'⟩
        have hs_meas : MeasurableSet
            (Prod.mk (a0, a') ⁻¹' {q : (α × (Fin m → α)) × (α × (Fin m → α)) |
              (q.1.1, q.2.1) ∈ t 0 ∧ ∀ i, (q.1.2 i, q.2.2 i) ∈ t i.succ}) :=
          hprod_meas.preimage (measurable_const.prodMk measurable_id)
        rw [MeasureTheory.Measure.prod_apply hs_meas]
        have hfac : ∀ y0, (MeasureTheory.Measure.pi (fun _ : Fin m => P))
              (Prod.mk y0 ⁻¹' (Prod.mk (a0, a') ⁻¹' {q | (q.1.1, q.2.1) ∈ t 0 ∧ ∀ i, (q.1.2 i, q.2.2 i) ∈ t i.succ})) =
            (t 0).indicator (fun _ => (1 : ENNReal)) (a0, y0) *
              (MeasureTheory.Measure.pi (fun _ : Fin m => P)) {y' | ∀ i, (a' i, y' i) ∈ t i.succ} := by
          intro y0
          by_cases h0 : (a0, y0) ∈ t 0
          · simp [Set.indicator_of_mem h0, Set.preimage, h0]
          · simp [Set.indicator_of_notMem h0, Set.preimage, h0]
        simp_rw [hfac]
        have hm0 : Measurable (fun y0 : α => (t 0).indicator (fun _ => (1 : ENNReal)) (a0, y0)) :=
          (measurable_const.indicator (ht 0)).comp (measurable_const.prodMk measurable_id)
        rw [MeasureTheory.lintegral_mul_const _ hm0]
        congr 1
        have hs_sub : MeasurableSet {y' : Fin m → α | ∀ i : Fin m, (a' i, y' i) ∈ t i.succ} :=
          hsub_meas.preimage (measurable_const.prodMk measurable_id)
        rw [← MeasureTheory.setLIntegral_one, ← MeasureTheory.lintegral_indicator hs_sub]
        rfl
      simp_rw [hinner]
      have hne_top_0 : ∀ a0, (∫⁻ y0, (t 0).indicator (fun _ => (1 : ENNReal)) (a0, y0) ∂P) ≠ ⊤ :=
        fun a0 => (lt_of_le_of_lt ((MeasureTheory.lintegral_mono fun y0 => by
          change (t 0).indicator (fun _ => (1 : ENNReal)) (a0, y0) ≤ 1
          by_cases h : (a0, y0) ∈ t 0
          · simp [Set.indicator_of_mem h]
          · simp [Set.indicator_of_notMem h]).trans_eq
          (by rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one])) ENNReal.one_lt_top).ne
      have hfm : Measurable (fun x : α × (Fin m → α) =>
          (∫⁻ y0, (t 0).indicator (fun _ => (1 : ENNReal)) (x.1, y0) ∂P) *
          (∫⁻ y', ({q : (Fin m → α) × (Fin m → α) | ∀ i, (q.1 i, q.2 i) ∈ t i.succ}).indicator
            (fun _ => (1 : ENNReal)) (x.2, y') ∂(MeasureTheory.Measure.pi (fun _ : Fin m => P)))) :=
        (((measurable_const.indicator (ht 0)).lintegral_prod_right').comp measurable_fst).mul
          (((measurable_const.indicator hsub_meas).lintegral_prod_right').comp measurable_snd)
      rw [MeasureTheory.lintegral_prod _ hfm.aemeasurable]
      simp_rw [MeasureTheory.lintegral_const_mul' _ _ (hne_top_0 _)]
      have hg_fst : Measurable (fun x : α => ∫⁻ y0, (t 0).indicator (fun _ => (1 : ENNReal)) (x, y0) ∂P) :=
        (measurable_const.indicator (ht 0)).lintegral_prod_right'
      rw [MeasureTheory.lintegral_mul_const _ hg_fst, Fin.prod_univ_succ]
      congr 1
      · rw [← MeasureTheory.lintegral_prod _ (measurable_const.indicator (ht 0)).aemeasurable,
          MeasureTheory.lintegral_indicator (ht 0), MeasureTheory.setLIntegral_one]
      · rw [← MeasureTheory.lintegral_prod _ (measurable_const.indicator hsub_meas).aemeasurable,
          MeasureTheory.lintegral_indicator hsub_meas, MeasureTheory.setLIntegral_one,
          ihm (fun i => t i.succ) (fun i => ht i.succ)]
  simpa [zip, Set.preimage, Set.mem_univ_pi] using hind n s hs

-- 4. Symmetrization + McDiarmid on a ball B(f0, r)

-- === MODULE: M08_Base.lean ===
lemma measurePreserving_swapBy_pi {α : Type*} [MeasurableSpace α]
    (P : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure P] (n : ℕ) (σ : Fin n → Bool) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => P)
    let swapBy : ((Fin n → α) × (Fin n → α)) → ((Fin n → α) × (Fin n → α)) :=
      fun p => (fun i => if σ i then p.1 i else p.2 i, fun i => if σ i then p.2 i else p.1 i)
    MeasureTheory.MeasurePreserving swapBy (μn.prod μn) (μn.prod μn) := by
  intro μn swapBy
  have hcoord : Measurable swapBy :=
    (measurable_pi_iff.mpr fun i => by
      by_cases h : σ i
      · simp only [h, ite_true]; exact (measurable_pi_apply i).comp measurable_fst
      · simp only [h, ite_false]; exact (measurable_pi_apply i).comp measurable_snd).prodMk
    (measurable_pi_iff.mpr fun i => by
      by_cases h : σ i
      · simp only [h, ite_true]; exact (measurable_pi_apply i).comp measurable_snd
      · simp only [h, ite_false]; exact (measurable_pi_apply i).comp measurable_fst)
  refine ⟨hcoord, ?_⟩
  let zip : ((Fin n → α) × (Fin n → α)) ≃ᵐ (Fin n → α × α) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun q => (fun i => (q i).1, fun i => (q i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => funext fun _ => rfl
      measurable_toFun := measurable_pi_iff.mpr fun i =>
        ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
      measurable_invFun := (measurable_pi_iff.mpr fun i =>
          measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_pi_iff.mpr fun i =>
          measurable_snd.comp (measurable_pi_apply i)) }
  have hzip_mp : MeasureTheory.MeasurePreserving zip (μn.prod μn)
      (MeasureTheory.Measure.pi (fun _ : Fin n => P.prod P)) :=
    measurePreserving_zip_pi P n
  have hcomp_eq : zip ∘ swapBy =
      (fun q i => if σ i then q i else (q i).swap) ∘ zip := by
    ext ⟨x, y⟩ i <;> by_cases h : σ i <;> simp [zip, swapBy, h]
  have hflip_mp : MeasureTheory.MeasurePreserving
      (fun q : Fin n → α × α => fun i => if σ i then q i else (q i).swap)
      (MeasureTheory.Measure.pi (fun _ : Fin n => P.prod P))
      (MeasureTheory.Measure.pi (fun _ : Fin n => P.prod P)) := by
    refine ⟨measurable_pi_iff.mpr fun i => by
      split_ifs
      · exact measurable_pi_apply i
      · exact measurable_swap.comp (measurable_pi_apply i), ?_⟩
    let f : Fin n → (α × α) → (α × α) := fun i q => if σ i then q else q.swap
    change MeasureTheory.Measure.map (fun q i => f i (q i))
      (MeasureTheory.Measure.pi (fun _ : Fin n => P.prod P)) =
      MeasureTheory.Measure.pi (fun _ : Fin n => P.prod P)
    rw [MeasureTheory.Measure.pi_map_pi (fun i => by
      dsimp only [f]; by_cases h : σ i
      · simp only [h, ite_true]; exact measurable_id.aemeasurable
      · simp only [h, ite_false]; exact measurable_swap.aemeasurable)]
    congr 1; funext i; dsimp only [f]; by_cases h : σ i
    · simp only [h, ite_true]; exact MeasureTheory.Measure.map_id
    · simp only [h, ite_false]; exact (MeasureTheory.Measure.measurePreserving_swap (μ := P) (ν := P)).map_eq
  have h1 : (μn.prod μn).map swapBy =
      ((μn.prod μn).map (zip ∘ swapBy)).map zip.symm := by
    rw [MeasureTheory.Measure.map_map zip.symm.measurable (zip.measurable.comp hcoord)]
    simp [Function.comp_def, zip.symm_apply_apply]
  rw [h1, hcomp_eq, ← MeasureTheory.Measure.map_map hflip_mp.measurable zip.measurable,
    hzip_mp.map_eq, hflip_mp.map_eq, ← hzip_mp.map_eq,
    MeasureTheory.Measure.map_map zip.symm.measurable zip.measurable]
  simp [Function.comp_def, zip.symm_apply_apply]

lemma measurable_finset_sup' {ι α : Type} [MeasurableSpace α]
    (T : Finset ι) (hT : T.Nonempty) (g : ι → α → ℝ)
    (hm : ∀ f ∈ T, Measurable (g f)) :
    Measurable (fun a => T.sup' hT (fun f => g f a)) := by
  classical
  induction T using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hT).elim
  | insert a s ha ihs =>
    by_cases hs : s.Nonempty
    · have heq : (fun x => (insert a s).sup' hT (fun f => g f x)) =
          fun x => max (g a x) (s.sup' hs (fun f => g f x)) := by
        ext x; exact Finset.sup'_insert hs _
      rw [heq]
      exact (hm a (Finset.mem_insert_self a s)).max
        (ihs hs fun f hf => hm f (Finset.mem_insert_of_mem hf))
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst he; simpa using hm a (Finset.mem_insert_self a ∅)

lemma rademacher_rad_le {d n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r)
    (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [MeasureTheory.IsProbabilityMeasure P]
    (X : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (hX_meas : ∀ f, Measurable (X f))
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty)
    (hX_bd : ∀ f ∈ T, ∀ p, |X f p| ≤ r)
    (σ : Fin n → Bool) (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    |T.sup' hT (fun f => (1 / (n : ℝ)) * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * X f (D i))| ≤ r := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨f1, hf1⟩ := hT
  rw [abs_le]
  have ht : ∀ f ∈ T, |(1 / (n : ℝ)) * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * X f (D i)| ≤ r := fun f hf => by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
    calc 1 / (n : ℝ) * |∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * X f (D i)|
        ≤ 1 / (n : ℝ) * ∑ i : Fin n, |(if σ i then (1 : ℝ) else -1) * X f (D i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ 1 / (n : ℝ) * ∑ _i : Fin n, r :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by
            rw [abs_mul]; have hs : |if σ i then (1 : ℝ) else -1| = 1 := by cases σ i <;> norm_num
            rw [hs, one_mul]; exact hX_bd f hf (D i)) (by positivity)
      _ = r := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hn_pos.ne']
  exact ⟨((abs_le.mp (ht f1 hf1)).1).trans
      (Finset.le_sup' (f := fun f => (1 / (n : ℝ)) * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * X f (D i)) hf1),
    Finset.sup'_le _ _ fun f hf => (abs_le.mp (ht f hf)).2⟩

lemma measurable_rademacher_sup {d n : ℕ}
    (X : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (hX_meas : ∀ f, Measurable (X f))
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty)
    (τ : Fin n → Bool) :
    Measurable (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ =>
      T.sup' hT (fun f => (1 / (n : ℝ)) * ∑ i : Fin n, (if τ i then (1 : ℝ) else -1) * X f (D i))) := by
  refine measurable_finset_sup' T hT
    (fun (f : EuclideanSpace ℝ (Fin d)) (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) =>
      (1 / (n : ℝ)) * ∑ i : Fin n, (if τ i then (1 : ℝ) else -1) * X f (D i))
    fun f _ => ?_
  have hs : Measurable (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ =>
      ∑ i : Fin n, (if τ i then (1 : ℝ) else -1) * X f (D i)) :=
    Finset.measurable_sum Finset.univ
      (f := fun (i : Fin n) (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) =>
        (if τ i then (1 : ℝ) else -1) * X f (D i))
      fun i _ => measurable_const.mul ((hX_meas f).comp (measurable_pi_apply i))
  exact measurable_const.mul hs

lemma rademacher_swap_term_le {d n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r)
    (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [MeasureTheory.IsProbabilityMeasure P]
    (X : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (hX_meas : ∀ f, Measurable (X f))
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty)
    (hX_bd : ∀ f ∈ T, ∀ p, |X f p| ≤ r)
    (Fsym : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) → ℝ)
    (hFsym_def : ∀ p, Fsym p = T.sup' hT (fun f => (1 / (n : ℝ)) * ∑ i : Fin n, (X f (p.2 i) - X f (p.1 i))))
    (hFsym_int : MeasureTheory.Integrable Fsym
      ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (MeasureTheory.Measure.pi (fun _ : Fin n => P))))
    (σ : Fin n → Bool) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => P)
    let swapBy : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) → _ :=
      fun p => (fun i => if σ i then p.1 i else p.2 i, fun i => if σ i then p.2 i else p.1 i)
    let rad (τ : Fin n → Bool) (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
      T.sup' hT (fun f => (1 / (n : ℝ)) * ∑ i : Fin n, (if τ i then (1 : ℝ) else -1) * X f (D i))
    ∫ p, Fsym (swapBy p) ∂(μn.prod μn) ≤ ∫ D, rad σ D ∂μn + ∫ D, rad (fun i => !(σ i)) D ∂μn := by
  intro μn swapBy rad
  have hswap_mp : MeasureTheory.MeasurePreserving swapBy (μn.prod μn) (μn.prod μn) :=
    measurePreserving_swapBy_pi P n σ
  have hrad_meas : ∀ τ : Fin n → Bool, Measurable (rad τ) :=
    fun τ => measurable_rademacher_sup X hX_meas T hT τ
  have hrad_int : ∀ τ : Fin n → Bool, MeasureTheory.Integrable (rad τ) μn := fun τ =>
    (MeasureTheory.integrable_const r).mono' (hrad_meas τ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun D => by
        rw [Real.norm_eq_abs]
        exact rademacher_rad_le hn hr P X hX_meas T hT hX_bd τ D)
  have hsplit_sym : ∀ p, Fsym (swapBy p) ≤ rad σ p.2 + rad (fun i => !(σ i)) p.1 := by
    intro p
    rw [hFsym_def]
    refine Finset.sup'_le hT _ fun f hf => ?_
    have hrew : (1 / (n : ℝ)) * ∑ i : Fin n, (X f ((swapBy p).2 i) - X f ((swapBy p).1 i)) =
        (1 / (n : ℝ)) * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * X f (p.2 i) +
        (1 / (n : ℝ)) * ∑ i : Fin n, (if !(σ i) then (1 : ℝ) else -1) * X f (p.1 i) := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [swapBy]; cases σ i <;> simp <;> ring
    rw [hrew]
    exact add_le_add
      (Finset.le_sup' (f := fun f => (1 / (n : ℝ)) * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * X f (p.2 i)) hf)
      (Finset.le_sup' (f := fun f => (1 / (n : ℝ)) * ∑ i : Fin n, (if !(σ i) then (1 : ℝ) else -1) * X f (p.1 i)) hf)
  have hi_L : MeasureTheory.Integrable (fun p => Fsym (swapBy p)) (μn.prod μn) :=
    hswap_mp.integrable_comp_of_integrable hFsym_int
  have hi_R1 : MeasureTheory.Integrable (fun p => rad σ p.2) (μn.prod μn) :=
    MeasureTheory.measurePreserving_snd.integrable_comp_of_integrable (hrad_int σ)
  have hi_R2 : MeasureTheory.Integrable (fun p => rad (fun i => !(σ i)) p.1) (μn.prod μn) :=
    MeasureTheory.measurePreserving_fst.integrable_comp_of_integrable (hrad_int (fun i => !(σ i)))
  have h1 : ∫ p, Fsym (swapBy p) ∂(μn.prod μn) ≤
      ∫ p, (rad σ p.2 + rad (fun i => !(σ i)) p.1) ∂(μn.prod μn) :=
    MeasureTheory.integral_mono hi_L (hi_R1.add hi_R2) hsplit_sym
  rw [MeasureTheory.integral_add hi_R1 hi_R2] at h1
  have he1 : ∫ p, rad σ p.2 ∂(μn.prod μn) = ∫ D, rad σ D ∂μn := by
    rw [← MeasureTheory.integral_map measurable_snd.aemeasurable (hrad_meas σ).aestronglyMeasurable,
      MeasureTheory.measurePreserving_snd.map_eq]
  have he2 : ∫ p, rad (fun i => !(σ i)) p.1 ∂(μn.prod μn) = ∫ D, rad (fun i => !(σ i)) D ∂μn := by
    rw [← MeasureTheory.integral_map measurable_fst.aemeasurable (hrad_meas (fun i => !(σ i))).aestronglyMeasurable,
      MeasureTheory.measurePreserving_fst.map_eq]
  rwa [he1, he2] at h1

lemma rademacher_symmetrization_step {d n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r)
    (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [MeasureTheory.IsProbabilityMeasure P]
    (X : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (hX_meas : ∀ f, Measurable (X f))
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty)
    (hX_bd : ∀ f ∈ T, ∀ p, |X f p| ≤ r)
    (Fsym : ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) → ℝ)
    (hFsym_def : ∀ p, Fsym p = T.sup' hT (fun f => (1 / (n : ℝ)) * ∑ i : Fin n, (X f (p.2 i) - X f (p.1 i))))
    (hFsym_meas : Measurable Fsym)
    (hFsym_int : MeasureTheory.Integrable Fsym
      ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (MeasureTheory.Measure.pi (fun _ : Fin n => P))))
    (hrad_bd_pt : ∀ (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
      (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
        T.sup' hT (fun f => (1 / (n : ℝ)) * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * X f (D i)) ≤
      r / Real.sqrt (n : ℝ)) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => P)
    ∫ p, Fsym p ∂(μn.prod μn) ≤ 2 * r / Real.sqrt (n : ℝ) := by
  intro μn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let swapBy (σ : Fin n → Bool)
      (p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) :=
    (fun i => if σ i then p.1 i else p.2 i, fun i => if σ i then p.2 i else p.1 i)
  have hswap_mp : ∀ σ : Fin n → Bool, MeasureTheory.MeasurePreserving (swapBy σ) (μn.prod μn) (μn.prod μn) :=
    fun σ => measurePreserving_swapBy_pi P n σ
  have hsym_eq : ∫ p, Fsym p ∂(μn.prod μn) =
      (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, ∫ p, Fsym (swapBy σ p) ∂(μn.prod μn) := by
    have hE : ∀ σ : Fin n → Bool, ∫ p, Fsym (swapBy σ p) ∂(μn.prod μn) = ∫ p, Fsym p ∂(μn.prod μn) := by
      intro σ
      rw [← MeasureTheory.integral_map (hswap_mp σ).measurable.aemeasurable hFsym_meas.aestronglyMeasurable,
        (hswap_mp σ).map_eq]
    simp_rw [hE, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) n).ne']
  let rad (σ : Fin n → Bool) (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
    T.sup' hT (fun f => (1 / (n : ℝ)) * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * X f (D i))
  have hrad_bd : ∀ σ D, |rad σ D| ≤ r :=
    fun σ D => rademacher_rad_le hn hr P X hX_meas T hT hX_bd σ D
  have hrad_meas : ∀ σ : Fin n → Bool, Measurable (rad σ) :=
    fun σ => measurable_rademacher_sup X hX_meas T hT σ
  have hrad_int : ∀ σ, MeasureTheory.Integrable (rad σ) μn := fun σ =>
    (MeasureTheory.integrable_const r).mono' (hrad_meas σ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun D => by simpa [Real.norm_eq_abs] using hrad_bd σ D)
  have hstep2_term : ∀ σ : Fin n → Bool,
      ∫ p, Fsym (swapBy σ p) ∂(μn.prod μn) ≤ ∫ D, rad σ D ∂μn + ∫ D, rad (fun i => !(σ i)) D ∂μn :=
    fun σ => rademacher_swap_term_le hn hr P X hX_meas T hT hX_bd Fsym hFsym_def hFsym_int σ
  have hrad_sum_bd : (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, ∫ D, rad σ D ∂μn ≤ r / Real.sqrt (n : ℝ) := by
    have hsum_eq : (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, ∫ D, rad σ D ∂μn =
        ∫ D, ((1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool, rad σ D) ∂μn := by
      rw [MeasureTheory.integral_const_mul,
        integral_finset_sum' Finset.univ (f := fun σ D => rad σ D) (fun σ _ => hrad_int σ)]
    rw [hsum_eq]
    have hmono := MeasureTheory.integral_mono
      ((integrable_finset_sum' Finset.univ (f := fun σ D => rad σ D) fun σ _ => hrad_int σ).const_mul (1 / (2 : ℝ) ^ n))
      (MeasureTheory.integrable_const (r / Real.sqrt (n : ℝ))) hrad_bd_pt
    rwa [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul] at hmono
  have hsum_le : ∑ σ : Fin n → Bool, ∫ p, Fsym (swapBy σ p) ∂(μn.prod μn) ≤
      ∑ σ : Fin n → Bool, (∫ D, rad σ D ∂μn + ∫ D, rad (fun i => !(σ i)) D ∂μn) :=
    Finset.sum_le_sum fun σ _ => hstep2_term σ
  have hneg_bij : ∑ σ : Fin n → Bool, ∫ D, rad (fun i => !(σ i)) D ∂μn =
      ∑ σ : Fin n → Bool, ∫ D, rad σ D ∂μn :=
    Equiv.sum_comp
      { toFun := fun σ i => !(σ i)
        invFun := fun σ i => !(σ i)
        left_inv := fun σ => by ext i; simp
        right_inv := fun σ => by ext i; simp }
      (fun σ => ∫ D, rad σ D ∂μn)
  rw [Finset.sum_add_distrib, hneg_bij] at hsum_le
  have h2_eq : 2 * r / Real.sqrt (n : ℝ) = 2 * (r / Real.sqrt (n : ℝ)) := by ring
  rw [hsym_eq, h2_eq]
  have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n)
  linarith only [h1, hrad_sum_bd]

lemma uniform_conv_finset_mean {d n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r)
    (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [MeasureTheory.IsProbabilityMeasure P]
    (X : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ)
    (hX_meas : ∀ f, Measurable (X f))
    (T : Finset (EuclideanSpace ℝ (Fin d))) (hT : T.Nonempty)
    (hX_bd : ∀ f ∈ T, ∀ p, |X f p| ≤ r)
    (hrad_bd_pt : ∀ (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
      (1 / (2 : ℝ) ^ n) * ∑ σ : Fin n → Bool,
        T.sup' hT (fun f => (1 / (n : ℝ)) * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * X f (D i)) ≤
      r / Real.sqrt (n : ℝ)) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => P)
    ∫ D, T.sup' hT (fun f => (∫ p, X f p ∂P) - (1 / (n : ℝ)) * ∑ i : Fin n, X f (D i)) ∂μn ≤
      2 * r / Real.sqrt (n : ℝ) := by
  intro μn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hX_int : ∀ f ∈ T, MeasureTheory.Integrable (X f) P := fun f hf =>
    (MeasureTheory.integrable_const r).mono' (hX_meas f).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hX_bd f hf p)
  let gap (f : EuclideanSpace ℝ (Fin d)) (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
    (∫ p, X f p ∂P) - (1 / (n : ℝ)) * ∑ i : Fin n, X f (D i)
  have hgap_meas : ∀ f, Measurable (gap f) := fun f =>
    measurable_const.sub (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
      (hX_meas f).comp (measurable_pi_apply i)))
  have hgap_bd : ∀ f ∈ T, ∀ D, |gap f D| ≤ 2 * r := fun f hf D => by
    dsimp only [gap]
    have hE : |∫ p, X f p ∂P| ≤ r := by
      calc |∫ p, X f p ∂P| ≤ ∫ p, |X f p| ∂P := by
            simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (X f)
        _ ≤ ∫ _p, r ∂P := MeasureTheory.integral_mono
            (hX_int f hf).norm (MeasureTheory.integrable_const r) (fun p => hX_bd f hf p)
        _ = r := by simp [MeasureTheory.integral_const]
    have hS : |(1 / (n : ℝ)) * ∑ i : Fin n, X f (D i)| ≤ r := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
      calc 1 / (n : ℝ) * |∑ i : Fin n, X f (D i)|
          ≤ 1 / (n : ℝ) * ∑ i : Fin n, |X f (D i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ 1 / (n : ℝ) * ∑ _i : Fin n, r :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hX_bd f hf (D i)) (by positivity)
        _ = r := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hn_pos.ne']
    linarith [abs_sub (∫ p, X f p ∂P) ((1 / (n : ℝ)) * ∑ i : Fin n, X f (D i))]
  have hsup_meas : ∀ {α : Type} [MeasurableSpace α] (g : EuclideanSpace ℝ (Fin d) → α → ℝ),
      (∀ f ∈ T, Measurable (g f)) → Measurable (fun a => T.sup' hT (fun f => g f a)) :=
    fun g hm => measurable_finset_sup' T hT g hm
  have hZN_int : MeasureTheory.Integrable (fun D => T.sup' hT (fun f => gap f D)) μn := by
    have hm : Measurable (fun D => T.sup' hT (fun f => gap f D)) :=
      hsup_meas gap fun f _ => hgap_meas f
    refine (MeasureTheory.integrable_const (2 * r)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun D => ?_)
    obtain ⟨f1, hf1⟩ := hT
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨((abs_le.mp (hgap_bd f1 hf1 D)).1).trans (Finset.le_sup' (f := fun f => gap f D) hf1),
      Finset.sup'_le _ _ fun f hf => (abs_le.mp (hgap_bd f hf D)).2⟩
  let Fsym (p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
    T.sup' hT (fun f => (1 / (n : ℝ)) * ∑ i : Fin n, (X f (p.2 i) - X f (p.1 i)))
  have hFsym_meas : Measurable Fsym :=
    hsup_meas (fun (f : EuclideanSpace ℝ (Fin d))
      (p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) =>
        (1 / (n : ℝ)) * ∑ i : Fin n, (X f (p.2 i) - X f (p.1 i))) fun f _ =>
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
        ((hX_meas f).comp ((measurable_pi_apply i).comp measurable_snd)).sub
        ((hX_meas f).comp ((measurable_pi_apply i).comp measurable_fst)))
  have hFsym_bd : ∀ p, |Fsym p| ≤ 2 * r := fun p => by
    obtain ⟨f1, hf1⟩ := hT
    rw [abs_le]
    have ht : ∀ f ∈ T, |(1 / (n : ℝ)) * ∑ i : Fin n, (X f (p.2 i) - X f (p.1 i))| ≤ 2 * r := fun f hf => by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
      calc 1 / (n : ℝ) * |∑ i : Fin n, (X f (p.2 i) - X f (p.1 i))|
          ≤ 1 / (n : ℝ) * ∑ i : Fin n, |X f (p.2 i) - X f (p.1 i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ 1 / (n : ℝ) * ∑ _i : Fin n, (2 * r) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by
              linarith [abs_sub (X f (p.2 i)) (X f (p.1 i)), hX_bd f hf (p.2 i), hX_bd f hf (p.1 i)]) (by positivity)
        _ = 2 * r := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hn_pos.ne']
    exact ⟨((abs_le.mp (ht f1 hf1)).1).trans
        (Finset.le_sup' (f := fun f => (1 / (n : ℝ)) * ∑ i : Fin n, (X f (p.2 i) - X f (p.1 i))) hf1),
      Finset.sup'_le _ _ fun f hf => (abs_le.mp (ht f hf)).2⟩
  have hFsym_int : MeasureTheory.Integrable Fsym (μn.prod μn) :=
    (MeasureTheory.integrable_const (2 * r)).mono' hFsym_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hFsym_bd p)
  have hghost : ∀ D, T.sup' hT (fun f => gap f D) ≤ ∫ D', Fsym (D, D') ∂μn := by
    intro D
    refine Finset.sup'_le hT _ fun f hf => ?_
    have heq_f : gap f D = ∫ D', (1 / (n : ℝ)) * ∑ i : Fin n, (X f (D' i) - X f (D i)) ∂μn := by
      have hi_c : ∀ i : Fin n, MeasureTheory.Integrable (fun D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ => X f (D' i)) μn :=
        fun i => (MeasureTheory.measurePreserving_eval (fun _ : Fin n => P) i).integrable_comp_of_integrable (hX_int f hf)
      have hE_i : ∀ i : Fin n, ∫ D', (X f (D' i) - X f (D i)) ∂μn = (∫ p, X f p ∂P) - X f (D i) := by
        intro i
        rw [MeasureTheory.integral_sub (hi_c i) (MeasureTheory.integrable_const _),
          MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
        have hcomp : ∫ D', X f (D' i) ∂μn = ∫ p, X f p ∂P := by
          rw [← MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
            (hX_meas f).aestronglyMeasurable,
            (MeasureTheory.measurePreserving_eval (fun _ : Fin n => P) i).map_eq]
        rw [hcomp]
      rw [MeasureTheory.integral_const_mul]
      have hsum_int : ∫ D', ∑ i : Fin n, (X f (D' i) - X f (D i)) ∂μn =
          ∑ i : Fin n, ∫ D', (X f (D' i) - X f (D i)) ∂μn :=
        integral_finset_sum' Finset.univ
          (f := fun (i : Fin n) (D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) => X f (D' i) - X f (D i))
          (fun i _ => (hi_c i).sub (MeasureTheory.integrable_const _))
      rw [hsum_int]
      simp_rw [hE_i, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp only [gap]; field_simp [hn_pos.ne']
    rw [heq_f]
    refine MeasureTheory.integral_mono ?_ ?_ (fun D' =>
      Finset.le_sup' (f := fun g => (1 / (n : ℝ)) * ∑ i : Fin n, (X g (D' i) - X g (D i))) hf)
    · refine (MeasureTheory.integrable_const (2 * r)).mono' ?_ (Filter.Eventually.of_forall fun D' => ?_)
      · exact (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
          ((hX_meas f).comp (measurable_pi_apply i)).sub measurable_const)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
        calc 1 / (n : ℝ) * |∑ i : Fin n, (X f (D' i) - X f (D i))|
            ≤ 1 / (n : ℝ) * ∑ i : Fin n, |X f (D' i) - X f (D i)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ 1 / (n : ℝ) * ∑ _i : Fin n, (2 * r) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by
                linarith [abs_sub (X f (D' i)) (X f (D i)), hX_bd f hf (D' i), hX_bd f hf (D i)]) (by positivity)
          _ = 2 * r := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hn_pos.ne']
    · exact (MeasureTheory.integrable_const (2 * r)).mono'
        (hFsym_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun D' => by simpa [Real.norm_eq_abs] using hFsym_bd (D, D'))
  have hstep1 : ∫ D, T.sup' hT (fun f => gap f D) ∂μn ≤ ∫ p, Fsym p ∂(μn.prod μn) := by
    rw [MeasureTheory.integral_prod Fsym hFsym_int]
    exact MeasureTheory.integral_mono hZN_int hFsym_int.integral_prod_left hghost
  have hstep2 := rademacher_symmetrization_step hn hr P X hX_meas T hT hX_bd Fsym
    (fun _ => rfl) hFsym_meas hFsym_int hrad_bd_pt
  linarith

lemma le_of_dense_closedBall {d : ℕ} (f0 : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : Continuous g) (B : ℝ)
    (seq : ℕ → Metric.closedBall f0 r) (hdense : DenseRange seq)
    (hbd : ∀ k : ℕ, g (seq k).1 ≤ B) :
    ∀ f : EuclideanSpace ℝ (Fin d), ‖f - f0‖ ≤ r → g f ≤ B := by
  intro f hf
  have hf_mem : f ∈ Metric.closedBall f0 r := by rwa [Metric.mem_closedBall, dist_eq_norm]
  have hcl : (⟨f, hf_mem⟩ : Metric.closedBall f0 r) ∈ closure (Set.range seq) :=
    hdense ⟨f, hf_mem⟩
  have hclosed : IsClosed {x : Metric.closedBall f0 r | g x.1 ≤ B} :=
    isClosed_le (hg.comp continuous_subtype_val) continuous_const
  have hsub : Set.range seq ⊆ {x : Metric.closedBall f0 r | g x.1 ≤ B} := by
    rintro _ ⟨k, rfl⟩; exact hbd k
  exact closure_minimal hsub hclosed hcl

-- === MODULE: M09_Base.lean ===
lemma uniform_conv_ball {d n : ℕ} (hn : 0 < n) {r delta : ℝ}
    (hr : 0 ≤ r) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [MeasureTheory.IsProbabilityMeasure P]
    (hvalid : ∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1)
    {loss dloss : ℝ → ℝ}
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (hlip : ∀ z, |dloss z| ≤ 1)
    (f0 : EuclideanSpace ℝ (Fin d)) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => P)
    let empLoss (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (f : EuclideanSpace ℝ (Fin d)) : ℝ :=
      (1 / (n : ℝ)) * ∑ i : Fin n, loss ((D i).2 * inner ℝ f (D i).1)
    let good : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
      {D | ∀ f, ‖f - f0‖ ≤ r →
        (expectedLoss P loss f - expectedLoss P loss f0) - (empLoss D f - empLoss D f0) ≤
          (r / Real.sqrt (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / delta)))}
    μn goodᶜ ≤ ENNReal.ofReal delta := by
  intro μn empLoss good
  haveI : MeasureTheory.IsProbabilityMeasure μn := inferInstance
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hloss_lip : ∀ z1 z2 : ℝ, |loss z1 - loss z2| ≤ |z1 - z2| := fun z1 z2 => by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hloss z).differentiableAt)
      (fun z _ => by rw [(hloss z).deriv, Real.norm_eq_abs]; exact hlip z)
      convex_univ (Set.mem_univ z2) (Set.mem_univ z1)
    simpa [Real.norm_eq_abs] using hmvt
  have hloss_cont : Continuous loss :=
    continuous_iff_continuousAt.mpr fun z => (hloss z).continuousAt
  -- Clamp invalid points to (0, 0) so bounded differences hold everywhere on the space!
  let clamp (p : EuclideanSpace ℝ (Fin d) × ℝ) : EuclideanSpace ℝ (Fin d) × ℝ :=
    if ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1 then p else (0, 0)
  have hclamp_valid : ∀ p, ‖(clamp p).1‖ ≤ 1 ∧ |(clamp p).2| ≤ 1 := fun p => by
    dsimp only [clamp]; split_ifs with h; exact h; simp
  have hclamp_meas : Measurable clamp := by
    refine Measurable.ite ?_ measurable_id measurable_const
    exact (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).measurableSet.inter
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet
  have hclamp_ae : clamp =ᵐ[P] id := by
    filter_upwards [hvalid] with p hp; simp [clamp, hp]
  have hdiff_pt : ∀ (f : EuclideanSpace ℝ (Fin d)), ‖f - f0‖ ≤ r →
      ∀ (p : EuclideanSpace ℝ (Fin d) × ℝ),
        |loss ((clamp p).2 * inner ℝ f (clamp p).1) - loss ((clamp p).2 * inner ℝ f0 (clamp p).1)| ≤ r := by
    intro f hf p
    have ⟨hx, hy⟩ := hclamp_valid p
    refine (hloss_lip _ _).trans ?_
    rw [← mul_sub, abs_mul, ← inner_sub_left]
    calc |(clamp p).2| * |inner ℝ (f - f0) (clamp p).1|
        ≤ |(clamp p).2| * (‖f - f0‖ * ‖(clamp p).1‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ 1 * (r * 1) := mul_le_mul hy (mul_le_mul hf hx (norm_nonneg _) hr)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = r := by ring
  let X (f : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
    loss ((clamp p).2 * inner ℝ f (clamp p).1) - loss ((clamp p).2 * inner ℝ f0 (clamp p).1)
  have hX_meas0 : ∀ f, Measurable (X f) := fun f =>
    (hloss_cont.measurable.comp ((measurable_snd.comp hclamp_meas).mul
      (measurable_const.inner (measurable_fst.comp hclamp_meas)))).sub
    (hloss_cont.measurable.comp ((measurable_snd.comp hclamp_meas).mul
      (measurable_const.inner (measurable_fst.comp hclamp_meas))))
  have hX_int : ∀ f, ‖f - f0‖ ≤ r → MeasureTheory.Integrable (X f) P := fun f hf =>
    (MeasureTheory.integrable_const r).mono' (hX_meas0 f).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hdiff_pt f hf p)
  have hEX_eq : ∀ f, ‖f - f0‖ ≤ r → ∫ p, X f p ∂P = expectedLoss P loss f - expectedLoss P loss f0 := by
    intro f hf
    have hi1 : MeasureTheory.Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        loss (p.2 * inner ℝ f p.1)) P := by
      refine (MeasureTheory.integrable_const (|loss 0| + ‖f‖)).mono' ?_ ?_
      · exact (hloss_cont.measurable.comp (measurable_snd.mul (measurable_const.inner measurable_fst))).aestronglyMeasurable
      · filter_upwards [hvalid] with p ⟨hx, hy⟩
        rw [Real.norm_eq_abs]
        have h1 := hloss_lip (p.2 * inner ℝ f p.1) 0
        rw [sub_zero] at h1
        have h2 : |p.2 * inner ℝ f p.1| ≤ ‖f‖ := by
          rw [abs_mul]
          calc |p.2| * |inner ℝ f p.1| ≤ 1 * (‖f‖ * 1) :=
                mul_le_mul hy ((abs_real_inner_le_norm f p.1).trans
                  (mul_le_mul_of_nonneg_left hx (norm_nonneg f))) (abs_nonneg _) zero_le_one
            _ = ‖f‖ := by ring
        linarith [(abs_sub_abs_le_abs_sub (loss (p.2 * inner ℝ f p.1)) (loss 0)).trans (h1.trans h2)]
    have hi2 : MeasureTheory.Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
        loss (p.2 * inner ℝ f0 p.1)) P := by
      refine (MeasureTheory.integrable_const (|loss 0| + ‖f0‖)).mono' ?_ ?_
      · exact (hloss_cont.measurable.comp (measurable_snd.mul (measurable_const.inner measurable_fst))).aestronglyMeasurable
      · filter_upwards [hvalid] with p ⟨hx, hy⟩
        rw [Real.norm_eq_abs]
        have h1 := hloss_lip (p.2 * inner ℝ f0 p.1) 0
        rw [sub_zero] at h1
        have h2 : |p.2 * inner ℝ f0 p.1| ≤ ‖f0‖ := by
          rw [abs_mul]
          calc |p.2| * |inner ℝ f0 p.1| ≤ 1 * (‖f0‖ * 1) :=
                mul_le_mul hy ((abs_real_inner_le_norm f0 p.1).trans
                  (mul_le_mul_of_nonneg_left hx (norm_nonneg f0))) (abs_nonneg _) zero_le_one
            _ = ‖f0‖ := by ring
        linarith [(abs_sub_abs_le_abs_sub (loss (p.2 * inner ℝ f0 p.1)) (loss 0)).trans (h1.trans h2)]
    have hae : X f =ᵐ[P] fun p => loss (p.2 * inner ℝ f p.1) - loss (p.2 * inner ℝ f0 p.1) := by
      filter_upwards [hvalid] with p hp; simp [X, clamp, hp]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_sub hi1 hi2]
    rfl
  -- Pick a countable dense subset of the closed ball B(f0, r)
  have hsep : TopologicalSpace.SeparableSpace (Metric.closedBall f0 r) := inferInstance
  have hne_ball : Nonempty (Metric.closedBall f0 r) := ⟨⟨f0, Metric.mem_closedBall_self hr⟩⟩
  obtain ⟨seq, hdense⟩ := TopologicalSpace.exists_dense_seq (Metric.closedBall f0 r)
  let seqF (k : ℕ) : EuclideanSpace ℝ (Fin d) := (seq k).1
  have hseq_mem : ∀ k : ℕ, ‖seqF k - f0‖ ≤ r := fun k => by
    have := (seq k).2; rwa [Metric.mem_closedBall, dist_eq_norm] at this
  let gap (f : EuclideanSpace ℝ (Fin d)) (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
    (∫ p, X f p ∂P) - (1 / (n : ℝ)) * ∑ i : Fin n, X f (D i)
  have hgap_bd : ∀ f, ‖f - f0‖ ≤ r → ∀ D, |gap f D| ≤ 2 * r := fun f hf D => by
    have h1 : |∫ p, X f p ∂P| ≤ r := by
      calc |∫ p, X f p ∂P| ≤ ∫ p, |X f p| ∂P := by
            simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (X f)
        _ ≤ ∫ _p, r ∂P := MeasureTheory.integral_mono (hX_int f hf).abs (MeasureTheory.integrable_const r)
            (fun p => hdiff_pt f hf p)
        _ = r := by simp [MeasureTheory.integral_const]
    have h2 : |(1 / (n : ℝ)) * ∑ i : Fin n, X f (D i)| ≤ r := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
      calc 1 / (n : ℝ) * |∑ i : Fin n, X f (D i)|
          ≤ 1 / (n : ℝ) * ∑ i : Fin n, |X f (D i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.mpr hn_pos.le)
        _ ≤ 1 / (n : ℝ) * ∑ _i : Fin n, r :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hdiff_pt f hf (D i))
              (one_div_nonneg.mpr hn_pos.le)
        _ = r := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hn_pos.ne']
    exact (abs_sub _ _).trans (by linarith)
  let Z (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
    ⨆ k : ℕ, gap (seqF k) D
  have hX_meas : ∀ f, Measurable (X f) := fun f =>
    (hloss_cont.measurable.comp ((measurable_snd.comp hclamp_meas).mul
      (measurable_const.inner (measurable_fst.comp hclamp_meas)))).sub
    (hloss_cont.measurable.comp ((measurable_snd.comp hclamp_meas).mul
      (measurable_const.inner (measurable_fst.comp hclamp_meas))))
  have hgap_meas : ∀ k : ℕ, Measurable (fun D => gap (seqF k) D) := fun k => by
    dsimp only [gap]
    exact measurable_const.sub (measurable_const.mul
      (Finset.measurable_sum (f := fun i (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) => X (seqF k) (D i))
        Finset.univ fun i _ => (hX_meas (seqF k)).comp (measurable_pi_apply i)))
  have hZ_meas : Measurable Z := Measurable.iSup hgap_meas
  have hZ_bd : ∀ D, |Z D| ≤ 2 * r := fun D => by
    have hbdd : BddAbove (Set.range (fun k : ℕ => gap (seqF k) D)) :=
      ⟨2 * r, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (hgap_bd (seqF k) (hseq_mem k) D)).2⟩
    rw [abs_le]
    refine ⟨?_, ciSup_le fun k => (abs_le.mp (hgap_bd (seqF k) (hseq_mem k) D)).2⟩
    exact ((abs_le.mp (hgap_bd (seqF 0) (hseq_mem 0) D)).1).trans (le_ciSup hbdd 0)
  have hZ_diff : ∀ (i : Fin n) (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
      (a : EuclideanSpace ℝ (Fin d) × ℝ), |Z (Function.update D i a) - Z D| ≤ 2 * r / (n : ℝ) := by
    have hle_dir : ∀ (i : Fin n) (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
        (a : EuclideanSpace ℝ (Fin d) × ℝ), Z (Function.update D i a) - Z D ≤ 2 * r / (n : ℝ) := by
      intro i D a
      have hbdd : BddAbove (Set.range (fun k : ℕ => gap (seqF k) D)) :=
        ⟨2 * r, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (hgap_bd (seqF k) (hseq_mem k) D)).2⟩
      have hsup : Z (Function.update D i a) ≤ Z D + 2 * r / (n : ℝ) := by
        refine ciSup_le fun k => ?_
        have hstep : gap (seqF k) (Function.update D i a) - gap (seqF k) D ≤ 2 * r / (n : ℝ) := by
          dsimp only [gap]
          have hsub : ∑ j : Fin n, X (seqF k) (D j) -
                ∑ j : Fin n, X (seqF k) (Function.update D i a j) =
              X (seqF k) (D i) - X (seqF k) a := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Function.update, hji]
            · intro h; exact (h (Finset.mem_univ i)).elim
          have heq : ((∫ p, X (seqF k) p ∂P) - 1 / (n : ℝ) * ∑ j, X (seqF k) (Function.update D i a j)) -
              ((∫ p, X (seqF k) p ∂P) - 1 / (n : ℝ) * ∑ j, X (seqF k) (D j)) =
              1 / (n : ℝ) * (X (seqF k) (D i) - X (seqF k) a) := by
            rw [← hsub]; ring
          rw [heq]
          have habs : X (seqF k) (D i) - X (seqF k) a ≤ 2 * r := by
            linarith [(abs_le.mp (hdiff_pt (seqF k) (hseq_mem k) (D i))).2,
              (abs_le.mp (hdiff_pt (seqF k) (hseq_mem k) a)).1]
          calc 1 / (n : ℝ) * (X (seqF k) (D i) - X (seqF k) a)
              ≤ 1 / (n : ℝ) * (2 * r) := mul_le_mul_of_nonneg_left habs (one_div_nonneg.mpr hn_pos.le)
            _ = 2 * r / (n : ℝ) := by ring
        linarith [le_ciSup hbdd k]
      linarith
    intro i D a
    rw [abs_le]
    refine ⟨?_, hle_dir i D a⟩
    have hrev := hle_dir i (Function.update D i a) (D i)
    simp only [Function.update_idem, Function.update_eq_self] at hrev
    linarith
  -- Expectation bound E[Z] <= 2 * r / sqrt(n) via finite truncation + symmetrization
  have hEZ_le : ∫ D, Z D ∂μn ≤ 2 * r / Real.sqrt (n : ℝ) := by
    let ZN (N : ℕ) (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
      (Finset.range (N + 1)).sup' (by simp) (fun k => gap (seqF k) D)
    have hZN_meas : ∀ N : ℕ, Measurable (ZN N) := by
      intro N
      induction N with
      | zero => simpa [ZN] using hgap_meas 0
      | succ N ih =>
        have hstep : ZN (N + 1) = fun D => max (ZN N D) (gap (seqF (N + 1)) D) := by
          ext D; dsimp only [ZN]
          apply le_antisymm
          · refine Finset.sup'_le _ _ fun k hk => ?_
            rw [Finset.mem_range] at hk
            by_cases hkeq : k = N + 1
            · subst hkeq; exact le_max_right _ _
            · exact (Finset.le_sup' (f := fun j => gap (seqF j) D) (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
          · exact max_le
              (Finset.sup'_le _ _ fun k hk =>
                Finset.le_sup' (f := fun j => gap (seqF j) D) (Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega)))
              (Finset.le_sup' (f := fun j => gap (seqF j) D) (Finset.mem_range.mpr (Nat.lt_succ_self (N + 1))))
        exact hstep ▸ (ih.max (hgap_meas (N + 1)))
    have hZN_bd : ∀ N D, |ZN N D| ≤ 2 * r := fun N D => by
      rw [abs_le]
      refine ⟨((abs_le.mp (hgap_bd (seqF 0) (hseq_mem 0) D)).1).trans
        (Finset.le_sup' (fun k => gap (seqF k) D) (by simp)),
        Finset.sup'_le _ _ fun k _ => (abs_le.mp (hgap_bd (seqF k) (hseq_mem k) D)).2⟩
    have hZN_int : ∀ N, MeasureTheory.Integrable (ZN N) μn := fun N =>
      (MeasureTheory.integrable_const (2 * r)).mono' (hZN_meas N).aestronglyMeasurable
        (Filter.Eventually.of_forall fun D => by simpa [Real.norm_eq_abs] using hZN_bd N D)
    have hEZN_le : ∀ N : ℕ, ∫ D, ZN N D ∂μn ≤ 2 * r / Real.sqrt (n : ℝ) := by
      intro N
      let T : Finset (EuclideanSpace ℝ (Fin d)) := (Finset.range (N + 1)).image seqF
      have hT : T.Nonempty := ⟨seqF 0, Finset.mem_image_of_mem _ (by simp)⟩
      have hT_ball : ∀ f ∈ T, ‖f - f0‖ ≤ r := by
        intro f hf; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf; exact hseq_mem k
      have hZN_T : ∀ D, ZN N D = T.sup' hT (fun f => gap f D) := fun D => by
        dsimp only [ZN, T]; rw [Finset.sup'_image]; rfl
      have hcongr_ZN : (fun D => ZN N D) =
          fun D => T.sup' hT (fun f => (∫ p, X f p ∂P) - (1 / (n : ℝ)) * ∑ i : Fin n, X f (D i)) := by
        ext D; exact hZN_T D
      rw [hcongr_ZN]
      exact uniform_conv_finset_mean hn hr P X hX_meas T hT
        (fun f hf p => hdiff_pt f (hT_ball f hf) p) fun D =>
        rademacher_ball_bound hn hr hloss hlip f0 T hT hT_ball
          (fun i => clamp (D i)) (fun i => hclamp_valid (D i))
    -- Dominated convergence as N → ∞
    have htend : ∀ D, Filter.Tendsto (fun N => ZN N D) Filter.atTop (nhds (Z D)) := by
      intro D
      have hmono : Monotone (fun N => ZN N D) := fun N1 N2 hle =>
        Finset.sup'_mono _ (Finset.range_mono (Nat.succ_le_succ hle)) (by simp)
      have hbdd : BddAbove (Set.range (fun N => ZN N D)) :=
        ⟨2 * r, by rintro _ ⟨N, rfl⟩; exact (abs_le.mp (hZN_bd N D)).2⟩
      have hsup_eq : (⨆ N : ℕ, ZN N D) = Z D := by
        have hbddZ : BddAbove (Set.range (fun k => gap (seqF k) D)) :=
          ⟨2 * r, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (hgap_bd (seqF k) (hseq_mem k) D)).2⟩
        apply le_antisymm
        · exact ciSup_le fun N => Finset.sup'_le _ _ fun k _ => le_ciSup hbddZ k
        · exact ciSup_le fun k =>
            (Finset.le_sup' (fun j => gap (seqF j) D) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
              (le_ciSup hbdd k)
      rw [← hsup_eq]
      exact tendsto_atTop_ciSup hmono hbdd
    have hlim_int : Filter.Tendsto (fun N => ∫ D, ZN N D ∂μn) Filter.atTop (nhds (∫ D, Z D ∂μn)) :=
      MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => 2 * r)
        (fun N => (hZN_meas N).aestronglyMeasurable) (MeasureTheory.integrable_const (2 * r))
        (fun N => Filter.Eventually.of_forall fun D => by simpa [Real.norm_eq_abs] using hZN_bd N D)
        (Filter.Eventually.of_forall htend)
    exact le_of_tendsto hlim_int (Filter.Eventually.of_forall hEZN_le)
  -- Apply McDiarmid to Z
  have hmc := hasSubgaussianMGF_mcdiarmid P n Z (2 * r / (n : ℝ)) (by positivity)
    hZ_meas ⟨2 * r, hZ_bd⟩ hZ_diff
  set epsT : ℝ := r * Real.sqrt (2 * Real.log (1 / delta) / (n : ℝ))
  have hlog_nn : 0 ≤ Real.log (1 / delta) := Real.log_nonneg (one_le_one_div hdelta hdelta1)
  have hepsT_nn : 0 ≤ epsT := by positivity
  have htail := hmc.measure_ge_le hepsT_nn
  by_cases hr0 : r = 0
  · subst hr0
    have hgood_univ : good = Set.univ := Set.eq_univ_iff_forall.mpr fun D f hf => by
      have hfeq : f = f0 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hf (norm_nonneg _)))
      subst hfeq; simp
    rw [hgood_univ, Set.compl_univ, MeasureTheory.measure_empty]; exact zero_le
  have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hprob_le : μn.real {D | epsT ≤ Z D - ∫ y, Z y ∂μn} ≤ delta := by
    refine htail.trans ?_
    have hvar : (((n : ℝ) * ((2 * r / (n : ℝ)) / 2) ^ 2).toNNReal : ℝ) = r ^ 2 / (n : ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]; field_simp [hn_pos.ne']
    rw [hvar]
    have harg : -epsT ^ 2 / (2 * (r ^ 2 / (n : ℝ))) = -Real.log (1 / delta) := by
      dsimp only [epsT]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hr_pos.ne', hn_pos.ne']
    rw [harg, Real.exp_neg, Real.exp_log (one_div_pos.mpr hdelta), one_div, inv_inv]
  -- On valid datasets where Z D < E[Z] + epsT, every f ∈ B(f0, r) satisfies the gap bound by continuity!
  have hvalid_ae : ∀ᵐ D ∂μn, validDataset D := by
    have hi : ∀ i : Fin n, ∀ᵐ D ∂μn, ‖(D i).1‖ ≤ 1 ∧ |(D i).2| ≤ 1 := fun i =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae hvalid
    exact MeasureTheory.ae_all_iff.mpr hi
  have hsub_ae : goodᶜ ≤ᵐ[μn] {D | epsT ≤ Z D - ∫ y, Z y ∂μn} := by
    filter_upwards [hvalid_ae] with D hD
    intro hnotgood
    by_contra hlt; push_neg at hlt
    apply hnotgood
    intro f hf
    have hD_cl : ∀ i, clamp (D i) = D i := fun i => by simp [clamp, hD i]
    have hgap_eq : ∀ g, ‖g - f0‖ ≤ r →
        gap g D = (expectedLoss P loss g - expectedLoss P loss f0) - (empLoss D g - empLoss D f0) := by
      intro g hg
      dsimp only [gap, empLoss]
      rw [hEX_eq g hg]
      congr 1; rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [X]; rw [hD_cl i]
    have hZ_bound : Z D ≤ (r / Real.sqrt (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / delta))) := by
      have heps_eq : epsT = (r / Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (1 / delta)) := by
        dsimp only [epsT]
        rw [Real.sqrt_div (by positivity : 0 ≤ 2 * Real.log (1 / delta))]; ring
      have h2_eq : 2 * r / Real.sqrt (n : ℝ) = (r / Real.sqrt (n : ℝ)) * 2 := by ring
      linarith only [hlt, hEZ_le, heps_eq, h2_eq]
    have hcont_gap : Continuous (fun g : EuclideanSpace ℝ (Fin d) => gap g D) := by
      -- gap g D = E[X g] - (1/n) ∑ X g (D i); both are continuous by 1-Lipschitzness of loss!
      have hlip_gap : LipschitzWith (Real.toNNReal 2) (fun g => gap g D) := by
        intro g1 g2
        rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm,
          ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        have hX_lip : ∀ p, |X g1 p - X g2 p| ≤ ‖g1 - g2‖ := fun p => by
          dsimp only [X]
          rw [show (loss _ - loss _) - (loss _ - loss _) =
            loss ((clamp p).2 * inner ℝ g1 (clamp p).1) - loss ((clamp p).2 * inner ℝ g2 (clamp p).1) by ring]
          refine (hloss_lip _ _).trans ?_
          rw [← mul_sub, abs_mul, ← inner_sub_left]
          have ⟨hx, hy⟩ := hclamp_valid p
          calc |(clamp p).2| * |inner ℝ (g1 - g2) (clamp p).1|
              ≤ 1 * (‖g1 - g2‖ * 1) := mul_le_mul hy
                ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
                (abs_nonneg _) zero_le_one
            _ = ‖g1 - g2‖ := by ring
        have hE1 : |∫ p, X g1 p ∂P - ∫ p, X g2 p ∂P| ≤ ‖g1 - g2‖ := by
          have hi1 : MeasureTheory.Integrable (X g1) P :=
            (MeasureTheory.integrable_const (|loss 0| + ‖g1‖ + (|loss 0| + ‖f0‖))).mono'
              ((hloss_cont.measurable.comp ((measurable_snd.comp hclamp_meas).mul
                (measurable_const.inner (measurable_fst.comp hclamp_meas)))).sub
               (hloss_cont.measurable.comp ((measurable_snd.comp hclamp_meas).mul
                (measurable_const.inner (measurable_fst.comp hclamp_meas))))).aestronglyMeasurable
              (Filter.Eventually.of_forall fun p => by
                rw [Real.norm_eq_abs]
                have ⟨hx, hy⟩ := hclamp_valid p
                have ha : |loss ((clamp p).2 * inner ℝ g1 (clamp p).1) - loss 0| ≤ ‖g1‖ := by
                  refine (hloss_lip _ _).trans ?_; rw [sub_zero, abs_mul]
                  exact (mul_le_mul hy ((abs_real_inner_le_norm _ _).trans
                    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (abs_nonneg _) zero_le_one).trans (by ring_nf; rfl)
                have hb : |loss ((clamp p).2 * inner ℝ f0 (clamp p).1) - loss 0| ≤ ‖f0‖ := by
                  refine (hloss_lip _ _).trans ?_; rw [sub_zero, abs_mul]
                  exact (mul_le_mul hy ((abs_real_inner_le_norm _ _).trans
                    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (abs_nonneg _) zero_le_one).trans (by ring_nf; rfl)
                dsimp only [X]
                linarith [(abs_sub_abs_le_abs_sub (loss ((clamp p).2 * inner ℝ g1 (clamp p).1)) (loss 0)).trans ha,
                  (abs_sub_abs_le_abs_sub (loss ((clamp p).2 * inner ℝ f0 (clamp p).1)) (loss 0)).trans hb,
                  abs_sub (loss ((clamp p).2 * inner ℝ g1 (clamp p).1)) (loss ((clamp p).2 * inner ℝ f0 (clamp p).1))])
          have hi2 : MeasureTheory.Integrable (X g2) P :=
            (MeasureTheory.integrable_const (|loss 0| + ‖g2‖ + (|loss 0| + ‖f0‖))).mono'
              ((hloss_cont.measurable.comp ((measurable_snd.comp hclamp_meas).mul
                (measurable_const.inner (measurable_fst.comp hclamp_meas)))).sub
               (hloss_cont.measurable.comp ((measurable_snd.comp hclamp_meas).mul
                (measurable_const.inner (measurable_fst.comp hclamp_meas))))).aestronglyMeasurable
              (Filter.Eventually.of_forall fun p => by
                rw [Real.norm_eq_abs]
                have ⟨hx, hy⟩ := hclamp_valid p
                have ha : |loss ((clamp p).2 * inner ℝ g2 (clamp p).1) - loss 0| ≤ ‖g2‖ := by
                  refine (hloss_lip _ _).trans ?_; rw [sub_zero, abs_mul]
                  exact (mul_le_mul hy ((abs_real_inner_le_norm _ _).trans
                    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (abs_nonneg _) zero_le_one).trans (by ring_nf; rfl)
                have hb : |loss ((clamp p).2 * inner ℝ f0 (clamp p).1) - loss 0| ≤ ‖f0‖ := by
                  refine (hloss_lip _ _).trans ?_; rw [sub_zero, abs_mul]
                  exact (mul_le_mul hy ((abs_real_inner_le_norm _ _).trans
                    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (abs_nonneg _) zero_le_one).trans (by ring_nf; rfl)
                dsimp only [X]
                linarith [(abs_sub_abs_le_abs_sub (loss ((clamp p).2 * inner ℝ g2 (clamp p).1)) (loss 0)).trans ha,
                  (abs_sub_abs_le_abs_sub (loss ((clamp p).2 * inner ℝ f0 (clamp p).1)) (loss 0)).trans hb,
                  abs_sub (loss ((clamp p).2 * inner ℝ g2 (clamp p).1)) (loss ((clamp p).2 * inner ℝ f0 (clamp p).1))])
          rw [← MeasureTheory.integral_sub hi1 hi2]
          calc |∫ p, (X g1 p - X g2 p) ∂P| ≤ ∫ p, |X g1 p - X g2 p| ∂P := by
                simpa [Real.norm_eq_abs] using
                  MeasureTheory.norm_integral_le_integral_norm (fun p => X g1 p - X g2 p)
            _ ≤ ∫ _p, ‖g1 - g2‖ ∂P := MeasureTheory.integral_mono (hi1.sub hi2).abs
                (MeasureTheory.integrable_const _) hX_lip
            _ = ‖g1 - g2‖ := by simp [MeasureTheory.integral_const]
        have hE2 : |(1 / (n : ℝ)) * ∑ i : Fin n, X g1 (D i) -
            (1 / (n : ℝ)) * ∑ i : Fin n, X g2 (D i)| ≤ ‖g1 - g2‖ := by
          rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
          calc 1 / (n : ℝ) * |∑ i, (X g1 (D i) - X g2 (D i))|
              ≤ 1 / (n : ℝ) * ∑ i : Fin n, |X g1 (D i) - X g2 (D i)| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ 1 / (n : ℝ) * ∑ _i : Fin n, ‖g1 - g2‖ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hX_lip (D i)) (by positivity)
            _ = ‖g1 - g2‖ := by simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hn_pos.ne']
        dsimp only [gap]
        rw [show (∫ p, X g1 p ∂P - _) - (∫ p, X g2 p ∂P - _) =
          (∫ p, X g1 p ∂P - ∫ p, X g2 p ∂P) - ((1 / (n : ℝ)) * ∑ i, X g1 (D i) - (1 / (n : ℝ)) * ∑ i, X g2 (D i)) by ring]
        exact (abs_sub _ _).trans (by linarith)
      exact hlip_gap.continuous
    have hbddZ : BddAbove (Set.range (fun k : ℕ => gap (seqF k) D)) :=
      ⟨2 * r, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (hgap_bd (seqF k) (hseq_mem k) D)).2⟩
    have hgap_le_Z : gap f D ≤ Z D :=
      le_of_dense_closedBall f0 r (fun g => gap g D) hcont_gap (Z D) seq hdense
        (fun k => le_ciSup hbddZ k) f hf
    rw [← hgap_eq f hf]
    exact hgap_le_Z.trans hZ_bound
  have hbad_le : μn goodᶜ ≤ μn {D | epsT ≤ Z D - ∫ y, Z y ∂μn} :=
    MeasureTheory.measure_mono_ae hsub_ae
  calc μn goodᶜ ≤ μn {D | epsT ≤ Z D - ∫ y, Z y ∂μn} := hbad_le
    _ = ENNReal.ofReal (μn.real {D | epsT ≤ Z D - ∫ y, Z y ∂μn}) := by
        rw [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal delta := ENNReal.ofReal_le_ofReal hprob_le

-- 5. Sridharan-SSS (2008) fast rate via peeling over r_k = 2^k / (lam * sqrt(n))

-- === MODULE: M10_Base.lean ===
lemma sridharan_fast_rate {d n : ℕ} (hn : 0 < n) {lam delta : ℝ}
    (hlam : 0 < lam) (hdelta : 0 < delta) (hdelta2 : delta < 1 / 2)
    (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [MeasureTheory.IsProbabilityMeasure P]
    (hvalid : ∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1)
    {loss dloss : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ loss)
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (hlip : ∀ z, |dloss z| ≤ 1) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => P)
    ∃ fRtr : EuclideanSpace ℝ (Fin d),
      (∀ f, regExpectedLoss lam P loss fRtr ≤ regExpectedLoss lam P loss f) ∧
      μn {D | ∀ f, regExpectedLoss lam P loss f - regExpectedLoss lam P loss fRtr ≤
        2 * (ermObj lam l2Reg loss D f - ermObj lam l2Reg loss D (ermSol lam l2Reg loss D)) +
          1000 * Real.log (1 / delta) / (lam * (n : ℝ))}ᶜ ≤ ENNReal.ofReal delta := by
  intro μn
  haveI : MeasureTheory.IsProbabilityMeasure μn := inferInstance
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hloss_lip : ∀ z1 z2 : ℝ, |loss z1 - loss z2| ≤ |z1 - z2| := fun z1 z2 => by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hloss z).differentiableAt)
      (fun z _ => by rw [(hloss z).deriv, Real.norm_eq_abs]; exact hlip z)
      convex_univ (Set.mem_univ z2) (Set.mem_univ z1)
    simpa [Real.norm_eq_abs] using hmvt
  have hloss_cont : Continuous loss := continuous_iff_continuousAt.mpr fun z => (hloss z).continuousAt
  have hL_int : ∀ f : EuclideanSpace ℝ (Fin d),
      MeasureTheory.Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => loss (p.2 * inner ℝ f p.1)) P := by
    intro f
    refine (MeasureTheory.integrable_const (|loss 0| + ‖f‖)).mono'
      (hloss_cont.measurable.comp (measurable_snd.mul (measurable_const.inner measurable_fst))).aestronglyMeasurable ?_
    filter_upwards [hvalid] with p ⟨hx, hy⟩
    rw [Real.norm_eq_abs]
    have h1 := hloss_lip (p.2 * inner ℝ f p.1) 0
    rw [sub_zero] at h1
    have h2 : |p.2 * inner ℝ f p.1| ≤ ‖f‖ := by
      rw [abs_mul]
      exact (mul_le_mul hy ((abs_real_inner_le_norm f p.1).trans
        (mul_le_mul_of_nonneg_left hx (norm_nonneg f))) (abs_nonneg _) zero_le_one).trans (by ring_nf; rfl)
    linarith [(abs_sub_abs_le_abs_sub (loss (p.2 * inner ℝ f p.1)) (loss 0)).trans (h1.trans h2)]
  -- Show regExpectedLoss is lam-strongly convex and continuous, so fRtr exists uniquely!
  have hsc_bar : stronglyConvex (regExpectedLoss lam P loss) lam := by
    intro a ha0 ha1 f g
    dsimp only [regExpectedLoss, expectedLoss]
    have hL_conv : ∫ p, loss (p.2 * inner ℝ (a • f + (1 - a) • g) p.1) ∂P ≤
        a * ∫ p, loss (p.2 * inner ℝ f p.1) ∂P + (1 - a) * ∫ p, loss (p.2 * inner ℝ g p.1) ∂P := by
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_add ((hL_int f).const_mul a) ((hL_int g).const_mul (1 - a))]
      refine MeasureTheory.integral_mono (hL_int _) (((hL_int f).const_mul a).add ((hL_int g).const_mul (1 - a))) fun p => ?_
      have hlin : p.2 * inner ℝ (a • f + (1 - a) • g) p.1 =
          a * (p.2 * inner ℝ f p.1) + (1 - a) * (p.2 * inner ℝ g p.1) := by
        rw [inner_add_left, inner_smul_left, inner_smul_left]; simp only [conj_trivial]; ring
      rw [hlin]
      simpa [smul_eq_mul] using hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha0.le (by linarith) (by ring)
    have hreg := stronglyConvex_const_mul hlam.le (stronglyConvex_l2Reg (d := d)) a ha0 ha1 f g
    dsimp only [l2Reg] at hreg
    linarith
  have hL_lip : ∀ f g : EuclideanSpace ℝ (Fin d),
      |expectedLoss P loss f - expectedLoss P loss g| ≤ ‖f - g‖ := by
    intro f g
    dsimp only [expectedLoss]
    rw [← MeasureTheory.integral_sub (hL_int f) (hL_int g)]
    calc |∫ p, (loss (p.2 * inner ℝ f p.1) - loss (p.2 * inner ℝ g p.1)) ∂P|
        ≤ ∫ p, |loss (p.2 * inner ℝ f p.1) - loss (p.2 * inner ℝ g p.1)| ∂P := by
          simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
            (fun p : EuclideanSpace ℝ (Fin d) × ℝ => loss (p.2 * inner ℝ f p.1) - loss (p.2 * inner ℝ g p.1))
      _ ≤ ∫ _p, ‖f - g‖ ∂P := by
          refine MeasureTheory.integral_mono_ae ((hL_int f).sub (hL_int g)).abs
            (MeasureTheory.integrable_const _) ?_
          filter_upwards [hvalid] with p ⟨hx, hy⟩
          refine (hloss_lip _ _).trans ?_
          rw [← mul_sub, abs_mul, ← inner_sub_left]
          exact (mul_le_mul hy ((abs_real_inner_le_norm (f - g) p.1).trans
            (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (abs_nonneg _) zero_le_one).trans (by ring_nf; rfl)
      _ = ‖f - g‖ := by simp [MeasureTheory.integral_const]
  have hbar_cont : Continuous (regExpectedLoss lam P loss) := by
    have hLc : Continuous (expectedLoss P loss) := by
      have : LipschitzWith 1 (expectedLoss P loss) := fun f g => by
        rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ENNReal.coe_one, one_mul]
        exact ENNReal.ofReal_le_ofReal (hL_lip f g)
      exact this.continuous
    exact hLc.add (continuous_const.mul (continuous_norm.pow 2))
  -- Existence of global minimizer fRtr via coercivity on closedBall 0 R
  set R : ℝ := 2 / lam + 1
  have hR_nn : 0 ≤ R := by positivity
  obtain ⟨fRtr, _, hfRtr_loc⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_nn⟩ hbar_cont.continuousOn
  have hfRtr_min : ∀ f, regExpectedLoss lam P loss fRtr ≤ regExpectedLoss lam P loss f := by
    intro f
    by_cases hf : f ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · exact hfRtr_loc hf
    · have hgt : R < ‖f‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hf
      have h0 : regExpectedLoss lam P loss 0 < regExpectedLoss lam P loss f := by
        dsimp only [regExpectedLoss]
        have h1 := hL_lip 0 f; rw [zero_sub, norm_neg] at h1
        have h2 : expectedLoss P loss 0 - ‖f‖ ≤ expectedLoss P loss f := by linarith [(abs_le.mp h1).2]
        have h3 : ‖f‖ < (lam / 2) * ‖f‖ ^ 2 := by
          have hpos : 0 < ‖f‖ := lt_of_le_of_lt hR_nn hgt
          have : 2 / lam < ‖f‖ := by linarith
          have : 2 < lam * ‖f‖ := (div_lt_iff₀' hlam).mp this
          nlinarith
        simp only [norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
        linarith
      exact (hfRtr_loc (Metric.mem_closedBall_self hR_nn)).trans h0.le
  -- Strong convexity quadratic growth around fRtr: (lam/2)||f - fRtr||^2 <= J_bar(f) - J_bar(fRtr)
  have hquad_growth : ∀ f, (lam / 2) * ‖f - fRtr‖ ^ 2 ≤
      regExpectedLoss lam P loss f - regExpectedLoss lam P loss fRtr := by
    intro f
    have hstep : ∀ a : ℝ, 0 < a → a < 1 →
        (lam / 2) * (1 - a) * ‖f - fRtr‖ ^ 2 ≤
        regExpectedLoss lam P loss f - regExpectedLoss lam P loss fRtr := by
      intro a ha0 ha1
      have hsc := hsc_bar a ha0 ha1 f fRtr
      have hmin := hfRtr_min (a • f + (1 - a) • fRtr)
      have hsub : a * ((lam / 2) * (1 - a) * ‖f - fRtr‖ ^ 2) ≤
          a * (regExpectedLoss lam P loss f - regExpectedLoss lam P loss fRtr) := by linarith
      exact le_of_mul_le_mul_left hsub ha0
    have htend : Filter.Tendsto (fun a : ℝ => (lam / 2) * (1 - a) * ‖f - fRtr‖ ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((lam / 2) * ‖f - fRtr‖ ^ 2)) := by
      have hc : Continuous (fun a : ℝ => (lam / 2) * (1 - a) * ‖f - fRtr‖ ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun a ha => hstep a ha.1 ha.2)
  refine ⟨fRtr, hfRtr_min, ?_⟩
  -- Peeling over r_k = 2^k / (lam * sqrt(n)), delta_k = delta / 2^(k+1)
  let rSeq (k : ℕ) : ℝ := (2 : ℝ) ^ k / (lam * Real.sqrt (n : ℝ))
  let dSeq (k : ℕ) : ℝ := delta / (2 : ℝ) ^ (k + 1)
  let empLoss (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (f : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (1 / (n : ℝ)) * ∑ i : Fin n, loss ((D i).2 * inner ℝ f (D i).1)
  let badK (k : ℕ) : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {D | ∀ f, ‖f - fRtr‖ ≤ rSeq k →
      (expectedLoss P loss f - expectedLoss P loss fRtr) - (empLoss D f - empLoss D fRtr) ≤
        (rSeq k / Real.sqrt (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / dSeq k)))}ᶜ
  have hbad_k : ∀ k : ℕ, μn (badK k) ≤ ENNReal.ofReal (dSeq k) := fun k =>
    uniform_conv_ball hn (by positivity) (by positivity)
      ((div_le_one (by positivity)).mpr (by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
        linarith))
      P hvalid hloss hlip fRtr
  have hsum_d : ∑' k : ℕ, ENNReal.ofReal (dSeq k) = ENNReal.ofReal delta := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (by
        have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (delta / 2)
        refine hg.congr fun k => ?_
        dsimp only [dSeq]; rw [pow_succ, one_div_pow]; ring)]
    congr 1
    have hrew : (fun k : ℕ => dSeq k) = fun k => (delta / 2) * (1 / 2 : ℝ) ^ k := by
      ext k; dsimp only [dSeq]; rw [pow_succ, one_div_pow]; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hvalid_ae : ∀ᵐ D ∂μn, validDataset D :=
    MeasureTheory.ae_all_iff.mpr fun i =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae hvalid
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL_gt : (1 / 2 : ℝ) < Real.log (1 / delta) := by
    have h1 : (2 : ℝ) < 1 / delta := by rw [lt_div_iff₀ hdelta]; linarith
    exact hlog2.trans (Real.log_lt_log (by norm_num) h1)
  have hsub_ae : {D | ∀ f, regExpectedLoss lam P loss f - regExpectedLoss lam P loss fRtr ≤
        2 * (ermObj lam l2Reg loss D f - ermObj lam l2Reg loss D (ermSol lam l2Reg loss D)) +
          1000 * Real.log (1 / delta) / (lam * (n : ℝ))}ᶜ ≤ᵐ[μn] ⋃ k : ℕ, badK k := by
    filter_upwards [hvalid_ae] with D hD hnotgood
    by_contra hnone
    simp only [Set.mem_iUnion, not_exists] at hnone
    have hgood_k : ∀ k f, ‖f - fRtr‖ ≤ rSeq k →
        (expectedLoss P loss f - expectedLoss P loss fRtr) - (empLoss D f - empLoss D fRtr) ≤
          (rSeq k / Real.sqrt (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / dSeq k))) :=
      fun k f hf => by have := hnone k; simp only [badK, Set.mem_compl_iff, not_not] at this; exact this f hf
    apply hnotgood
    intro f
    have hsol_min : ermObj lam l2Reg loss D (ermSol lam l2Reg loss D) ≤ ermObj lam l2Reg loss D fRtr := by
      have hex := stronglyConvex_existsUnique_min hlam
        (fun w => ermObj_hasGradientAt lam hasGradientAt_l2Reg hloss D w)
        (ermObj_stronglyConvex hlam stronglyConvex_l2Reg hconv D)
      have hspec : ∀ w, ermObj lam l2Reg loss D (ermSol lam l2Reg loss D) ≤ ermObj lam l2Reg loss D w := by
        dsimp only [ermSol]; rw [dif_pos hex]; exact (Classical.choose_spec hex).1
      exact hspec fRtr
    have hsol_nn : 0 ≤ ermObj lam l2Reg loss D f - ermObj lam l2Reg loss D (ermSol lam l2Reg loss D) := by
      have hex := stronglyConvex_existsUnique_min hlam
        (fun w => ermObj_hasGradientAt lam hasGradientAt_l2Reg hloss D w)
        (ermObj_stronglyConvex hlam stronglyConvex_l2Reg hconv D)
      have hspec : ∀ w, ermObj lam l2Reg loss D (ermSol lam l2Reg loss D) ≤ ermObj lam l2Reg loss D w := by
        dsimp only [ermSol]; rw [dif_pos hex]; exact (Classical.choose_spec hex).1
      linarith [hspec f]
    have hbar_split : regExpectedLoss lam P loss f - regExpectedLoss lam P loss fRtr =
        (ermObj lam l2Reg loss D f - ermObj lam l2Reg loss D fRtr) +
        ((expectedLoss P loss f - expectedLoss P loss fRtr) - (empLoss D f - empLoss D fRtr)) := by
      dsimp only [regExpectedLoss, ermObj, l2Reg, empLoss]; ring
    have hlog_split : ∀ k : ℕ, Real.sqrt (2 * Real.log (1 / dSeq k)) ≤
        Real.sqrt (2 * Real.log (1 / delta)) + Real.sqrt (2 * ((k : ℝ) + 1)) := by
      intro k
      have h1 : Real.log (1 / dSeq k) = Real.log (1 / delta) + ((k : ℝ) + 1) * Real.log 2 := by
        dsimp only [dSeq]
        rw [one_div_div, div_eq_mul_inv, show (2 : ℝ) ^ (k + 1) * delta⁻¹ = (1 / delta) * (2 : ℝ) ^ (k + 1) by ring,
          Real.log_mul (one_div_pos.mpr hdelta).ne' (by positivity), Real.log_pow]
        push_cast; ring
      have h2 : Real.log (1 / dSeq k) ≤ Real.log (1 / delta) + ((k : ℝ) + 1) := by
        rw [h1]; nlinarith [Real.log_two_lt_d9]
      have h3 : 2 * Real.log (1 / dSeq k) ≤ 2 * Real.log (1 / delta) + 2 * ((k : ℝ) + 1) := by linarith
      have h4 : (Real.sqrt (2 * Real.log (1 / delta)) + Real.sqrt (2 * ((k : ℝ) + 1))) ^ 2 ≥
          2 * Real.log (1 / delta) + 2 * ((k : ℝ) + 1) := by
        rw [add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]
        nlinarith [Real.sqrt_nonneg (2 * Real.log (1 / delta)), Real.sqrt_nonneg (2 * ((k : ℝ) + 1))]
      have hnn_d : 0 ≤ 2 * Real.log (1 / dSeq k) := by
        have hk_nn : 0 ≤ (k : ℝ) + 1 := by positivity
        nlinarith [h1, hL_gt, Real.log_two_gt_d9]
      nlinarith only [h3, h4, Real.sqrt_nonneg (2 * Real.log (1 / dSeq k)),
        Real.sqrt_nonneg (2 * Real.log (1 / delta)), Real.sqrt_nonneg (2 * ((k : ℝ) + 1)),
        Real.sq_sqrt hnn_d]
    have hsqrt_le_lin : Real.sqrt (2 * Real.log (1 / delta)) ≤ 2 * Real.log (1 / delta) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ 2 * Real.log (1 / delta) by linarith), hL_gt]
    by_cases h0 : ‖f - fRtr‖ ≤ rSeq 0
    · have hg := hgood_k 0 f h0
      have hls := hlog_split 0
      have hdenom : rSeq 0 / Real.sqrt (n : ℝ) = 1 / (lam * (n : ℝ)) := by
        dsimp only [rSeq]; simp only [pow_zero]
        have hs : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        field_simp [hlam.ne', (Real.sqrt_pos.mpr hn_pos).ne']; linarith
      have hrhs : (rSeq 0 / Real.sqrt (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / dSeq 0))) ≤
          1000 * Real.log (1 / delta) / (lam * (n : ℝ)) := by
        rw [hdenom]
        have hsqrt2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hbr : 2 + Real.sqrt (2 * Real.log (1 / dSeq 0)) ≤ 1000 * Real.log (1 / delta) := by
          simp only [Nat.cast_zero, zero_add, mul_one] at hls; linarith
        calc 1 / (lam * (n : ℝ)) * _ ≤ 1 / (lam * (n : ℝ)) * (1000 * Real.log (1 / delta)) :=
              mul_le_mul_of_nonneg_left hbr (by positivity)
          _ = 1000 * Real.log (1 / delta) / (lam * (n : ℝ)) := by ring
      linarith
    · push_neg at h0
      -- Find k ≥ 1 such that rSeq (k - 1) < ‖f - fRtr‖ ≤ rSeq k
      have hex_k : ∃ k : ℕ, ‖f - fRtr‖ ≤ rSeq k := by
        obtain ⟨k, hk⟩ := exists_nat_gt (‖f - fRtr‖ * (lam * Real.sqrt (n : ℝ)))
        refine ⟨k, ?_⟩
        dsimp only [rSeq]
        rw [le_div_iff₀ (by positivity)]
        have h2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by
          exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
        linarith
      let k : ℕ := Nat.find hex_k
      have hk_le : ‖f - fRtr‖ ≤ rSeq k := Nat.find_spec hex_k
      have hk_pos : 0 < k := by
        by_contra hkz; have : k = 0 := Nat.eq_zero_of_not_pos hkz
        rw [this] at hk_le; linarith
      have hk_prev : rSeq (k - 1) < ‖f - fRtr‖ :=
        lt_of_not_ge (Nat.find_min hex_k (Nat.sub_lt hk_pos one_pos))
      have hr_double : rSeq k = 2 * rSeq (k - 1) := by
        dsimp only [rSeq]
        have : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
          rcases Nat.exists_eq_succ_of_ne_zero hk_pos.ne' with ⟨k', hk'⟩
          rw [hk']; simp [pow_succ]; ring
        rw [this]; ring
      have hrk_le_2norm : rSeq k ≤ 2 * ‖f - fRtr‖ := by linarith
      have hg := hgood_k k f hk_le
      have hls := hlog_split k
      -- Term 1: (rSeq k / sqrt n) * (2 + sqrt(2 L)) <= (lam / 32) * rSeq k^2 + 160 * L / (lam * n)
      have hterm1 : (rSeq k / Real.sqrt (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / delta))) ≤
          (lam / 32) * (rSeq k) ^ 2 + 160 * Real.log (1 / delta) / (lam * (n : ℝ)) := by
        have hamgm : ∀ a b : ℝ, a * b ≤ (lam / 32) * a ^ 2 + (8 / lam) * b ^ 2 := fun a b => by
          have : 0 ≤ (lam / 32) * (a - (16 / lam) * b) ^ 2 := by positivity
          field_simp [hlam.ne'] at this ⊢; linarith
        have h := hamgm (rSeq k) ((2 + Real.sqrt (2 * Real.log (1 / delta))) / Real.sqrt (n : ℝ))
        have hrew : (rSeq k / Real.sqrt (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / delta))) =
            rSeq k * ((2 + Real.sqrt (2 * Real.log (1 / delta))) / Real.sqrt (n : ℝ)) := by ring
        rw [hrew]
        refine h.trans (add_le_add_right ?_ _)
        rw [div_pow, Real.sq_sqrt hn_pos.le]
        have hsq : (2 + Real.sqrt (2 * Real.log (1 / delta))) ^ 2 ≤ 20 * Real.log (1 / delta) := by
          rw [add_sq, Real.sq_sqrt (by linarith)]
          nlinarith [hsqrt_le_lin, hL_gt]
        calc (8 / lam) * ((2 + Real.sqrt (2 * Real.log (1 / delta))) ^ 2 / (n : ℝ))
            ≤ (8 / lam) * (20 * Real.log (1 / delta) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq hn_pos.le) (by positivity)
          _ = 160 * Real.log (1 / delta) / (lam * (n : ℝ)) := by ring
      -- Term 2: (rSeq k / sqrt n) * sqrt(2*(k+1)) <= (lam / 32) * rSeq k^2 + 160 / (lam * n)
      have hterm2 : (rSeq k / Real.sqrt (n : ℝ)) * Real.sqrt (2 * ((k : ℝ) + 1)) ≤
          (lam / 32) * (rSeq k) ^ 2 + 160 / (lam * (n : ℝ)) := by
        have hseq_bd : (2 : ℝ) ^ k * Real.sqrt (2 * ((k : ℝ) + 1)) ≤ (4 : ℝ) ^ k / 32 + 160 := by
          by_cases hk8 : 8 ≤ k
          · have h1 : Real.sqrt (2 * ((k : ℝ) + 1)) ≤ (2 : ℝ) ^ k / 32 := by
              have hlin : 2 * ((k : ℝ) + 1) ≤ ((2 : ℝ) ^ k / 32) ^ 2 := by
                have hind : ∀ m : ℕ, 8 ≤ m → 2 * (m + 1) * 1024 ≤ 4 ^ m := by
                  intro m hm
                  induction m, hm using Nat.le_induction with
                  | base => norm_num
                  | succ m hm ih =>
                    have hstep1 : 2 * (m + 1 + 1) * 1024 ≤ 4 * (2 * (m + 1) * 1024) := by linarith
                    have hstep2 : 4 * (2 * (m + 1) * 1024) ≤ 4 * 4 ^ m := Nat.mul_le_mul_left 4 ih
                    have h4 : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
                    exact hstep1.trans (hstep2.trans (le_of_eq h4.symm))
                have hcast : (2 * ((k : ℝ) + 1)) * 1024 ≤ (4 : ℝ) ^ k := by
                  exact_mod_cast hind k hk8
                have h24 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
                rw [div_pow, h24]; linarith
              exact (Real.sqrt_le_iff).mpr ⟨by positivity, hlin⟩
            have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
            have h24 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
            have hmul : (2 : ℝ) ^ k * ((2 : ℝ) ^ k / 32) = (4 : ℝ) ^ k / 32 := by rw [mul_div_assoc', h24]
            linarith
          · push_neg at hk8
            have hk_le7 : k ≤ 7 := by omega
            have h2k : (2 : ℝ) ^ k ≤ 128 := by
              have : 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) hk_le7
              exact_mod_cast this
            have hsq4 : Real.sqrt (2 * ((k : ℝ) + 1)) ≤ 4 := by
              rw [Real.sqrt_le_iff]; constructor; norm_num
              have : (k : ℝ) ≤ 7 := by exact_mod_cast hk_le7
              linarith
            have hsmall : (2 : ℝ) ^ k * Real.sqrt (2 * ((k : ℝ) + 1)) ≤ (4 : ℝ) ^ k / 32 + 160 := by
              have h4k_nn : (0 : ℝ) ≤ (4 : ℝ) ^ k / 32 := by positivity
              have h1 : (2 : ℝ) ^ k * Real.sqrt (2 * ((k : ℝ) + 1)) ≤ (2 : ℝ) ^ k * 4 :=
                mul_le_mul_of_nonneg_left hsq4 (by positivity)
              have h4k : (2 : ℝ) ^ k * 4 ≤ (4 : ℝ) ^ k / 32 + 160 := by
                interval_cases k <;> norm_num
              linarith
            exact hsmall
        have hLHS : (rSeq k / Real.sqrt (n : ℝ)) * Real.sqrt (2 * ((k : ℝ) + 1)) =
            ((2 : ℝ) ^ k * Real.sqrt (2 * ((k : ℝ) + 1))) / (lam * (n : ℝ)) := by
          dsimp only [rSeq]
          have hs : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          field_simp [hlam.ne', (Real.sqrt_pos.mpr hn_pos).ne']
          ring_nf; rw [Real.sq_sqrt hn_pos.le]
        have hRHS : (lam / 32) * (rSeq k) ^ 2 + 160 / (lam * (n : ℝ)) =
            ((4 : ℝ) ^ k / 32 + 160) / (lam * (n : ℝ)) := by
          dsimp only [rSeq]
          have h24 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le, h24]
          field_simp [hlam.ne', hn_pos.ne']
        rw [hLHS, hRHS]
        exact div_le_div_of_nonneg_right hseq_bd (by positivity)
      have hsq_rk : (lam / 16) * (rSeq k) ^ 2 ≤ (1 / 2) *
          (regExpectedLoss lam P loss f - regExpectedLoss lam P loss fRtr) := by
        have hrk_nn : 0 ≤ rSeq k := by positivity
        have h1 : (rSeq k) ^ 2 ≤ 4 * ‖f - fRtr‖ ^ 2 := by nlinarith only [hrk_le_2norm, hrk_nn, norm_nonneg (f - fRtr)]
        have h2 := hquad_growth f
        linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ lam / 16)]
      have hcomb : (rSeq k / Real.sqrt (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / dSeq k))) ≤
          (1 / 2) * (regExpectedLoss lam P loss f - regExpectedLoss lam P loss fRtr) +
          500 * Real.log (1 / delta) / (lam * (n : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left (show 2 + Real.sqrt (2 * Real.log (1 / dSeq k)) ≤
            (2 + Real.sqrt (2 * Real.log (1 / delta))) + Real.sqrt (2 * ((k : ℝ) + 1)) by linarith)
          (by positivity : 0 ≤ rSeq k / Real.sqrt (n : ℝ))
        rw [mul_add] at h1
        have h2 : 160 / (lam * (n : ℝ)) ≤ 340 * Real.log (1 / delta) / (lam * (n : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith [hL_gt]) (by positivity)
        have h3 : 160 * Real.log (1 / delta) / (lam * (n : ℝ)) + 340 * Real.log (1 / delta) / (lam * (n : ℝ)) =
            500 * Real.log (1 / delta) / (lam * (n : ℝ)) := by ring
        linarith
      have hsol_gap : regExpectedLoss lam P loss f - regExpectedLoss lam P loss fRtr ≤
          (ermObj lam l2Reg loss D f - ermObj lam l2Reg loss D (ermSol lam l2Reg loss D)) +
          (1 / 2) * (regExpectedLoss lam P loss f - regExpectedLoss lam P loss fRtr) +
          500 * Real.log (1 / delta) / (lam * (n : ℝ)) := by linarith only [hbar_split, hsol_min, hg, hcomb]
      have h500 : 2 * (500 * Real.log (1 / delta) / (lam * (n : ℝ))) =
          1000 * Real.log (1 / delta) / (lam * (n : ℝ)) := by ring
      linarith only [hsol_gap, h500]
  calc μn _ ≤ μn (⋃ k : ℕ, badK k) := MeasureTheory.measure_mono_ae hsub_ae
    _ ≤ ∑' k : ℕ, μn (badK k) := MeasureTheory.measure_iUnion_le badK
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (dSeq k) := ENNReal.tsum_le_tsum hbad_k
    _ = ENNReal.ofReal delta := hsum_d

-- Continuity (hence Borel measurability) of ermSol and objPerturbSol in (D, b)
lemma continuous_finset_sum' {X M ι : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → X → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hstep : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma ermSol_continuous_l2 {n d : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam)
    {loss dloss : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ loss)
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (hcont_dloss : Continuous dloss) :
    Continuous (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ => ermSol lam l2Reg loss D) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hspec : ∀ (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (w : EuclideanSpace ℝ (Fin d)),
      ermObj lam (@l2Reg d) loss D (ermSol lam (@l2Reg d) loss D) ≤ ermObj lam (@l2Reg d) loss D w := by
    intro D
    have hex := stronglyConvex_existsUnique_min hlam
      (fun f => ermObj_hasGradientAt lam (hasGradientAt_l2Reg (d := d)) hloss D f)
      (ermObj_stronglyConvex hlam (stronglyConvex_l2Reg (d := d)) hconv D)
    dsimp only [ermSol]; rw [dif_pos hex]; exact (Classical.choose_spec hex).1
  rw [continuous_iff_continuousAt]
  intro D0
  let f0 := ermSol lam l2Reg loss D0
  let gradD (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (f : EuclideanSpace ℝ (Fin d)) :=
    (1 / (n : ℝ)) • ∑ i : Fin n, ((D i).2 * dloss ((D i).2 * inner ℝ f (D i).1)) • (D i).1 + lam • f
  have hbound : ∀ D, ‖ermSol lam l2Reg loss D - f0‖ ≤ (1 / lam) * ‖gradD D f0 - gradD D0 f0‖ := by
    intro D
    have hg0 : gradD D0 f0 = 0 :=
      grad_eq_zero_of_isMin (ermObj_hasGradientAt lam hasGradientAt_l2Reg hloss D0 f0) (hspec D0)
    have hgD : gradD D (ermSol lam l2Reg loss D) = 0 :=
      grad_eq_zero_of_isMin (ermObj_hasGradientAt lam hasGradientAt_l2Reg hloss D _) (hspec D)
    have hmono := stronglyConvex_monotone
      (fun f => ermObj_hasGradientAt lam hasGradientAt_l2Reg hloss D f)
      (ermObj_stronglyConvex hlam stronglyConvex_l2Reg hconv D)
      (ermSol lam l2Reg loss D) f0
    change lam * ‖ermSol lam l2Reg loss D - f0‖ ^ 2 ≤
      inner ℝ (gradD D (ermSol lam l2Reg loss D) - gradD D f0) (ermSol lam l2Reg loss D - f0) at hmono
    rw [hgD, zero_sub, show -gradD D f0 = gradD D0 f0 - gradD D f0 by rw [hg0, zero_sub]] at hmono
    have hcs := real_inner_le_norm (gradD D0 f0 - gradD D f0) (ermSol lam l2Reg loss D - f0)
    rw [norm_sub_rev] at hcs
    have hineq := hmono.trans hcs
    by_cases h0 : ‖ermSol lam l2Reg loss D - f0‖ = 0
    · rw [h0]; positivity
    · have hp : 0 < ‖ermSol lam l2Reg loss D - f0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hst : lam * ‖ermSol lam l2Reg loss D - f0‖ ≤ ‖gradD D f0 - gradD D0 f0‖ := by
        nlinarith
      have h := (le_div_iff₀' hlam).mpr hst
      rwa [div_eq_inv_mul, ← one_div] at h
  have hcont_g : Continuous (fun D => (1 / lam) * ‖gradD D f0 - gradD D0 f0‖) := by
    have hsum_c : Continuous (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ =>
        (1 / (n : ℝ)) • ∑ i : Fin n, ((D i).2 * dloss ((D i).2 * inner ℝ f0 (D i).1)) • (D i).1) := by
      refine (continuous_const (y := (1 / (n : ℝ)))).smul (continuous_finset_sum' (Finset.univ : Finset (Fin n))
        (f := fun (i : Fin n) (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) =>
          ((D i).2 * dloss ((D i).2 * inner ℝ f0 (D i).1)) • (D i).1) fun i _ => ?_)
      have hci : Continuous (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ => D i) := continuous_apply i
      have hx := continuous_fst.comp hci
      have hy := continuous_snd.comp hci
      exact (hy.mul (hcont_dloss.comp (hy.mul (continuous_const.inner hx)))).smul hx
    exact continuous_const.mul (continuous_norm.comp ((hsum_c.add continuous_const).sub continuous_const))
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont_g.continuousAt (x := D0)) ε hε
  refine ⟨δ, hδ, fun D hD => ?_⟩
  have hval := hball hD
  rw [Real.dist_eq, sub_self, norm_zero, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at hval
  rw [dist_eq_norm]
  exact (hbound D).trans_lt hval

lemma objPerturbSol_continuous_joint_l2 {n d : ℕ} (hn : 0 < n)
    {lam delta : ℝ} (hlam : 0 < lam) (hdelta : 0 ≤ delta)
    {loss dloss : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ loss)
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (hcont_dloss : Continuous dloss) :
    Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) =>
      objPerturbSol lam delta l2Reg loss p.1 p.2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [continuous_iff_continuousAt]
  intro p0
  let f0 := objPerturbSol lam delta l2Reg loss p0.1 p0.2
  have hinv := fun (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) =>
    objPerturbMap_leftInverse_sol hn hlam hdelta (hasGradientAt_l2Reg (d := d))
      (stronglyConvex_l2Reg (d := d)) hconv hloss D
  have hbound : ∀ p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d),
      ‖objPerturbSol lam delta l2Reg loss p.1 p.2 - f0‖ ≤
      (1 / ((n : ℝ) * (lam + delta))) *
        ‖(p.2 - p0.2) - (objPerturbMap lam delta id dloss p.1 f0 -
          objPerturbMap lam delta id dloss p0.1 f0)‖ := by
    intro p
    have hmono := objPerturbMap_stronglyMonotone hn hlam hdelta hasGradientAt_l2Reg
      stronglyConvex_l2Reg hconv hloss p.1 (objPerturbSol lam delta l2Reg loss p.1 p.2) f0
    have hinv0 : objPerturbMap lam delta id dloss p0.1 f0 = p0.2 := (hinv p0.1).2 p0.2
    have hinv1 : objPerturbMap lam delta id dloss p.1 (objPerturbSol lam delta l2Reg loss p.1 p.2) = p.2 :=
      (hinv p.1).2 p.2
    change (n : ℝ) * (lam + delta) * ‖objPerturbSol lam delta l2Reg loss p.1 p.2 - f0‖ ≤
      ‖objPerturbMap lam delta id dloss p.1 (objPerturbSol lam delta l2Reg loss p.1 p.2) -
        objPerturbMap lam delta id dloss p.1 f0‖ at hmono
    rw [hinv1] at hmono
    have heq : p.2 - objPerturbMap lam delta id dloss p.1 f0 =
        (p.2 - p0.2) - (objPerturbMap lam delta id dloss p.1 f0 -
          objPerturbMap lam delta id dloss p0.1 f0) := by
      rw [hinv0]; abel
    rw [heq] at hmono
    have hpos : 0 < (n : ℝ) * (lam + delta) := by positivity
    have h := (le_div_iff₀' hpos).mpr hmono
    rwa [div_eq_inv_mul, ← one_div] at h
  have hcont_m : Continuous (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ =>
      objPerturbMap lam delta id dloss D f0) := by
    dsimp only [objPerturbMap, id]
    refine (continuous_const.sub (continuous_finset_sum' (Finset.univ : Finset (Fin n))
      (f := fun (i : Fin n) (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) =>
        ((D i).2 * dloss ((D i).2 * inner ℝ f0 (D i).1)) • (D i).1) fun i _ => ?_)).sub continuous_const
    have hci : Continuous (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ => D i) := continuous_apply i
    have hx := continuous_fst.comp hci
    have hy := continuous_snd.comp hci
    exact (hy.mul (hcont_dloss.comp (hy.mul (continuous_const.inner hx)))).smul hx
  have hcont_rhs : Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) =>
      (1 / ((n : ℝ) * (lam + delta))) *
        ‖(p.2 - p0.2) - (objPerturbMap lam delta id dloss p.1 f0 -
          objPerturbMap lam delta id dloss p0.1 f0)‖) :=
    continuous_const.mul (continuous_norm.comp
      ((continuous_snd.sub continuous_const).sub ((hcont_m.comp continuous_fst).sub continuous_const)))
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont_rhs.continuousAt (x := p0)) ε hε
  refine ⟨δ, hδ, fun p hp => ?_⟩
  have hval := hball hp
  rw [Real.dist_eq, sub_self, sub_self, sub_zero, norm_zero, mul_zero, sub_zero,
    abs_of_nonneg (by positivity)] at hval
  rw [dist_eq_norm]
  exact (hbound p).trans_lt hval

-- Helper for Theorem 3 (aux_claim_11)
lemma continuous_expectedLoss_of_lip {d : ℕ}
    (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [MeasureTheory.IsProbabilityMeasure P]
    (hvalid : ∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1)
    {loss dloss : ℝ → ℝ}
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (hlip : ∀ z, |dloss z| ≤ 1) :
    Continuous (expectedLoss P loss) := by
  have hloss_lip : ∀ z1 z2 : ℝ, |loss z1 - loss z2| ≤ |z1 - z2| := fun z1 z2 => by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hloss z).differentiableAt)
      (fun z _ => by rw [(hloss z).deriv, Real.norm_eq_abs]; exact hlip z)
      convex_univ (Set.mem_univ z2) (Set.mem_univ z1)
    simpa [Real.norm_eq_abs] using hmvt
  have hli : ∀ w : EuclideanSpace ℝ (Fin d), MeasureTheory.Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      loss (p.2 * inner ℝ w p.1)) P := fun w => by
    refine (MeasureTheory.integrable_const (|loss 0| + ‖w‖)).mono'
      ((continuous_iff_continuousAt.mpr fun z => (hloss z).continuousAt).measurable.comp
        (measurable_snd.mul (measurable_const.inner measurable_fst))).aestronglyMeasurable ?_
    filter_upwards [hvalid] with p ⟨hx, hy⟩
    rw [Real.norm_eq_abs]
    have h1 := hloss_lip (p.2 * inner ℝ w p.1) 0; rw [sub_zero] at h1
    have h2 : |p.2 * inner ℝ w p.1| ≤ ‖w‖ := by
      rw [abs_mul]
      have hi_le : |inner ℝ w p.1| ≤ ‖w‖ := by
        calc |inner ℝ w p.1| ≤ ‖w‖ * ‖p.1‖ := abs_real_inner_le_norm w p.1
          _ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg w)
          _ = ‖w‖ := mul_one _
      calc |p.2| * |inner ℝ w p.1| ≤ 1 * ‖w‖ := mul_le_mul hy hi_le (abs_nonneg _) zero_le_one
        _ = ‖w‖ := one_mul _
    linarith [(abs_sub_abs_le_abs_sub (loss (p.2 * inner ℝ w p.1)) (loss 0)).trans (h1.trans h2)]
  have hlip_L : LipschitzWith 1 (expectedLoss P loss) := fun f g => by
    rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, ENNReal.coe_one, one_mul]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [expectedLoss]; rw [← MeasureTheory.integral_sub (hli f) (hli g)]
    calc |∫ p, (loss (p.2 * inner ℝ f p.1) - loss (p.2 * inner ℝ g p.1)) ∂P|
        ≤ ∫ p, |loss (p.2 * inner ℝ f p.1) - loss (p.2 * inner ℝ g p.1)| ∂P := by
          have hni := MeasureTheory.norm_integral_le_integral_norm (μ := P)
            (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
              loss (p.2 * inner ℝ f p.1) - loss (p.2 * inner ℝ g p.1))
          rw [Real.norm_eq_abs] at hni
          exact hni.trans_eq (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ => Real.norm_eq_abs _))
      _ ≤ ∫ _p, ‖f - g‖ ∂P := by
          refine MeasureTheory.integral_mono_ae ((hli f).sub (hli g)).abs (MeasureTheory.integrable_const _) ?_
          filter_upwards [hvalid] with p ⟨hx, hy⟩
          refine (hloss_lip _ _).trans ?_; rw [← mul_sub, abs_mul, ← inner_sub_left]
          have hi_le : |inner ℝ (f - g) p.1| ≤ ‖f - g‖ := by
            calc |inner ℝ (f - g) p.1| ≤ ‖f - g‖ * ‖p.1‖ := abs_real_inner_le_norm (f - g) p.1
              _ ≤ ‖f - g‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
              _ = ‖f - g‖ := mul_one _
          calc |p.2| * |inner ℝ (f - g) p.1| ≤ 1 * ‖f - g‖ := mul_le_mul hy hi_le (abs_nonneg _) zero_le_one
            _ = ‖f - g‖ := one_mul _
      _ = ‖f - g‖ := by rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  exact hlip_L.continuous

lemma continuous_ermObj_comp {X : Type*} [TopologicalSpace X] {n d : ℕ}
    (lam : ℝ) {loss : ℝ → ℝ} (hc_loss : Continuous loss)
    (f1 : X → Fin n → EuclideanSpace ℝ (Fin d) × ℝ)
    (f2 : X → EuclideanSpace ℝ (Fin d))
    (h1 : Continuous f1) (h2 : Continuous f2) :
    Continuous (fun x => ermObj lam l2Reg loss (f1 x) (f2 x)) := by
  dsimp only [ermObj, l2Reg]
  refine (continuous_const.mul (continuous_finset_sum' (Finset.univ : Finset (Fin n))
    (f := fun (i : Fin n) (x : X) => loss ((f1 x i).2 * inner ℝ (f2 x) (f1 x i).1)) fun i _ => ?_)).add
    (continuous_const.mul (continuous_const.mul ((continuous_norm.comp h2).pow 2)))
  have hci : Continuous (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ => D i) := continuous_apply i
  have hi : Continuous (fun x : X => f1 x i) := hci.comp h1
  exact hc_loss.comp ((continuous_snd.comp hi).mul (h2.inner (continuous_fst.comp hi)))

lemma alg1_arith_bounds {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {epsg epsp delta c normf0 : ℝ}
    (hepsg : 0 < epsg) (_hepsg1 : epsg ≤ 1) (hepsp : 0 < epsp)
    (hdelta : 0 < delta) (hdelta2 : delta < 1 / 2) (hc : 0 ≤ c) (hf0_pos : 0 < normf0)
    (hn1 : 20000 * (normf0 ^ 2 * Real.log (1 / delta) / epsg ^ 2) < (n : ℝ))
    (hn2 : 20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * normf0 / (epsg * epsp)) < (n : ℝ))
    (hn3 : 20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * Real.sqrt c * normf0 ^ 2 /
      (epsg ^ ((3 : ℝ) / 2) * epsp)) < (n : ℝ)) :
    let lam : ℝ := epsg / normf0 ^ 2
    let optBd : ℝ := 2 * (d : ℝ) ^ 2 * (c + lam) * (Real.log ((d : ℝ) / delta)) ^ 2 /
      (lam ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2)
    2 * optBd + 1000 * Real.log (1 / delta) / (lam * (n : ℝ)) + epsg / 2 ≤ epsg := by
  intro lam optBd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlogd_pos : 0 < Real.log ((d : ℝ) / delta) :=
    Real.log_pos (by rw [one_lt_div hdelta]; linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd])
  have hterm_sss : 1000 * Real.log (1 / delta) / (lam * (n : ℝ)) ≤ epsg / 6 := by
    dsimp only [lam]
    have : 1000 * Real.log (1 / delta) * normf0 ^ 2 ≤ (epsg ^ 2 / 6) * (n : ℝ) := by
      have h1 := (div_lt_iff₀ (pow_pos hepsg 2)).mp
        (show 20000 * (normf0 ^ 2 * Real.log (1 / delta)) / epsg ^ 2 < (n : ℝ) by
          have heq : 20000 * (normf0 ^ 2 * Real.log (1 / delta)) / epsg ^ 2 =
              20000 * (normf0 ^ 2 * Real.log (1 / delta) / epsg ^ 2) := by ring
          rwa [heq])
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    field_simp [hf0_pos.ne']
    nlinarith
  have hterm_opt_lam : 2 * (2 * (d : ℝ) ^ 2 * lam * (Real.log ((d : ℝ) / delta)) ^ 2 /
      (lam ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2)) ≤ epsg / 6 := by
    have hsimp : 2 * (2 * (d : ℝ) ^ 2 * lam * (Real.log ((d : ℝ) / delta)) ^ 2 /
        (lam ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2)) =
      4 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * normf0) ^ 2 / (epsg * (n : ℝ) ^ 2 * epsp ^ 2) := by
      dsimp only [lam]; field_simp [hepsg.ne', hepsp.ne', hn_pos.ne', hf0_pos.ne']; ring
    rw [hsimp, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 : (d : ℝ) * Real.log ((d : ℝ) / delta) * normf0 < (n : ℝ) * (epsg * epsp) / 20000 := by
      have := (div_lt_iff₀ (mul_pos hepsg hepsp)).mp
        (show 20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * normf0) / (epsg * epsp) < (n : ℝ) by
          simpa [mul_div_assoc] using hn2)
      linarith
    have hsq : ((d : ℝ) * Real.log ((d : ℝ) / delta) * normf0) ^ 2 ≤
        ((n : ℝ) * (epsg * epsp)) ^ 2 / (20000 : ℝ) ^ 2 := by
      nlinarith [mul_pos (mul_pos hd_pos hlogd_pos) hf0_pos]
    have h24 : 24 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * normf0) ^ 2 ≤
        ((n : ℝ) * (epsg * epsp)) ^ 2 := by
      nlinarith [hsq, sq_nonneg ((n : ℝ) * (epsg * epsp))]
    have hEq : epsg * (epsg * (n : ℝ) ^ 2 * epsp ^ 2) = ((n : ℝ) * (epsg * epsp)) ^ 2 := by ring
    linarith [h24, hEq]
  have hterm_opt_c : 2 * (2 * (d : ℝ) ^ 2 * c * (Real.log ((d : ℝ) / delta)) ^ 2 /
      (lam ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2)) ≤ epsg / 6 := by
    have hsimp : 2 * (2 * (d : ℝ) ^ 2 * c * (Real.log ((d : ℝ) / delta)) ^ 2 /
        (lam ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2)) =
      4 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * Real.sqrt c * normf0 ^ 2) ^ 2 /
        (epsg ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2) := by
      dsimp only [lam]
      have hsc : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc
      field_simp [hepsg.ne', hepsp.ne', hn_pos.ne', hf0_pos.ne']
      rw [hsc]; ring
    rw [hsimp, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hrpow : (epsg ^ ((3 : ℝ) / 2)) ^ 2 = epsg ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hepsg.le]; norm_num
    have h3 : (d : ℝ) * Real.log ((d : ℝ) / delta) * Real.sqrt c * normf0 ^ 2 <
        (n : ℝ) * (epsg ^ ((3 : ℝ) / 2) * epsp) / 20000 := by
      have := (div_lt_iff₀ (mul_pos (Real.rpow_pos_of_pos hepsg _) hepsp)).mp
        (show 20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * Real.sqrt c * normf0 ^ 2) /
          (epsg ^ ((3 : ℝ) / 2) * epsp) < (n : ℝ) by simpa [mul_div_assoc] using hn3)
      linarith
    have hsq : ((d : ℝ) * Real.log ((d : ℝ) / delta) * Real.sqrt c * normf0 ^ 2) ^ 2 ≤
        ((n : ℝ) * (epsg ^ ((3 : ℝ) / 2) * epsp)) ^ 2 / (20000 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (mul_pos hd_pos hlogd_pos).le (Real.sqrt_nonneg c)) (sq_nonneg normf0)]
    rw [mul_pow (n : ℝ), mul_pow (epsg ^ ((3 : ℝ) / 2)), hrpow] at hsq
    have hden_pos : 0 ≤ (n : ℝ) ^ 2 * (epsg ^ 3 * epsp ^ 2) := by positivity
    have hge : 4 * (epsg ^ 3 * (n : ℝ) ^ 2 * epsp ^ 2 / (20000 : ℝ) ^ 2) ≤
        epsg ^ 3 * (n : ℝ) ^ 2 * epsp ^ 2 / 6 := by linarith only [hden_pos]
    have hmul4 := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)
    have hnorm_eq : 4 * ((n : ℝ) ^ 2 * (epsg ^ 3 * epsp ^ 2) / (20000 : ℝ) ^ 2) =
        4 * (epsg ^ 3 * (n : ℝ) ^ 2 * epsp ^ 2 / (20000 : ℝ) ^ 2) := by ring
    have heq6 : epsg * (epsg ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2) = epsg ^ 3 * (n : ℝ) ^ 2 * epsp ^ 2 := by ring
    linarith only [hmul4, hnorm_eq, hge, heq6]
  have hsplit : optBd = 2 * (d : ℝ) ^ 2 * c * (Real.log ((d : ℝ) / delta)) ^ 2 /
      (lam ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2) +
    2 * (d : ℝ) ^ 2 * lam * (Real.log ((d : ℝ) / delta)) ^ 2 /
      (lam ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2) := by
    dsimp only [optBd]; ring
  rw [hsplit]; linarith

-- === MODULE: M11_Base.lean ===
theorem aux_prove_claim_11 : aux_claim_11 := by
  -- Use explicit universal constant C = 20000
  refine ⟨20000, by norm_num, ?_⟩
  intro d n hd hn epsg epsp delta c hepsg hepsg1 hepsp hdelta hdelta2 hc P _ hvalid
    loss dloss hconv hloss hlip hdloss_lip f0 hf0 hn_gt
  dsimp only
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hf0_pos : 0 < ‖f0‖ := norm_pos_iff.mpr hf0
  set lam : ℝ := epsg / ‖f0‖ ^ 2
  have hlam_pos : 0 < lam := by positivity
  set beta : ℝ := (n : ℝ) * lam * epsp / 2
  have hbeta_pos : 0 < beta := by positivity
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => P)
  let ν := outputPerturbMeasure d beta 0
  haveI : MeasureTheory.IsProbabilityMeasure μn := inferInstance
  haveI : MeasureTheory.IsProbabilityMeasure ν := ⟨outputPerturbMeasure_univ d hbeta_pos 0⟩
  have hlog_pos : 0 < Real.log (1 / delta) := Real.log_pos (by rw [one_lt_div hdelta]; linarith)
  have hlogd_pos : 0 < Real.log ((d : ℝ) / delta) :=
    Real.log_pos (by rw [one_lt_div hdelta]; linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd])
  -- Extract the 3 sample complexity lower bounds
  have hn1 : 20000 * (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2) < (n : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hn_gt
  have hn2 : 20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp)) < (n : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (by norm_num)) hn_gt
  have hn3 : 20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * Real.sqrt c * ‖f0‖ ^ 2 /
      (epsg ^ ((3 : ℝ) / 2) * epsp)) < (n : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (by norm_num)) hn_gt
  -- Fast rate event E1 (prob >= 1 - delta over D)
  obtain ⟨fRtr, hfRtr_min, hE1_bad⟩ := sridharan_fast_rate hn hlam_pos hdelta hdelta2 P hvalid hconv hloss hlip
  let E1 : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {D | ∀ f, regExpectedLoss lam P loss f - regExpectedLoss lam P loss fRtr ≤
      2 * (ermObj lam l2Reg loss D f - ermObj lam l2Reg loss D (ermSol lam l2Reg loss D)) +
        1000 * Real.log (1 / delta) / (lam * (n : ℝ))}
  -- Optimization error event E2 (for each valid D, prob >= 1 - delta over b)
  set optBd : ℝ := 2 * (d : ℝ) ^ 2 * (c + lam) * (Real.log ((d : ℝ) / delta)) ^ 2 /
    (lam ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2)
  let E2 : Set ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) :=
    {p | ermObj lam l2Reg loss p.1 (alg1Out lam loss p.1 p.2) ≤
      ermObj lam l2Reg loss p.1 (ermSol lam l2Reg loss p.1) + optBd}
  -- Show deterministic algebraic bound: 2 * optBd + 1000 * log(1/delta) / (lam * n) + epsg / 2 <= epsg
  have hopt_sum : 2 * optBd + 1000 * Real.log (1 / delta) / (lam * (n : ℝ)) + epsg / 2 ≤ epsg :=
    alg1_arith_bounds hd hn hepsg hepsg1.le hepsp hdelta hdelta2 hc hf0_pos hn1 hn2 hn3
  -- Bound μn.prod ν of E2ᶜ via Tonelli + aux_prove_claim_10
  have hE2_meas : MeasurableSet E2 := by
    have hc_dl : Continuous dloss := hdloss_lip.continuous
    have hc_sol : Continuous (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ => ermSol lam l2Reg loss D) :=
      ermSol_continuous_l2 hn hlam_pos hconv hloss hc_dl
    have hc_loss : Continuous loss := continuous_iff_continuousAt.mpr fun z => (hloss z).continuousAt
    have hc_lhs : Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) =>
        ermObj lam l2Reg loss p.1 (alg1Out lam loss p.1 p.2)) :=
      continuous_ermObj_comp lam hc_loss Prod.fst (fun p => ermSol lam l2Reg loss p.1 + p.2)
        continuous_fst ((hc_sol.comp continuous_fst).add continuous_snd)
    have hc_rhs : Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) =>
        ermObj lam l2Reg loss p.1 (ermSol lam l2Reg loss p.1) + optBd) :=
      (continuous_ermObj_comp lam hc_loss Prod.fst (fun p => ermSol lam l2Reg loss p.1)
        continuous_fst (hc_sol.comp continuous_fst)).add continuous_const
    exact (isClosed_le hc_lhs hc_rhs).measurableSet
  have hvalid_ae : ∀ᵐ D ∂μn, validDataset D :=
    MeasureTheory.ae_all_iff.mpr fun i =>
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae hvalid
  have hE2_bad : (μn.prod ν) E2ᶜ ≤ ENNReal.ofReal delta := by
    rw [MeasureTheory.Measure.prod_apply hE2_meas.compl]
    calc ∫⁻ D, ν (Prod.mk D ⁻¹' E2ᶜ) ∂μn
        ≤ ∫⁻ _D, ENNReal.ofReal delta ∂μn := by
          refine MeasureTheory.lintegral_mono_ae ?_
          filter_upwards [hvalid_ae] with D hD
          have hex := stronglyConvex_existsUnique_min hlam_pos
            (fun f => ermObj_hasGradientAt lam hasGradientAt_l2Reg hloss D f)
            (ermObj_stronglyConvex hlam_pos stronglyConvex_l2Reg hconv D)
          have hspec : ∀ f, ermObj lam l2Reg loss D (ermSol lam l2Reg loss D) ≤ ermObj lam l2Reg loss D f := by
            dsimp only [ermSol]; rw [dif_pos hex]; exact (Classical.choose_spec hex).1
          have hc10 := aux_prove_claim_10 n d hn lam epsp c 1 delta hlam_pos hepsp hc zero_le_one hdelta
            l2Reg id (fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
            loss dloss hasGradientAt_l2Reg hess_l2Reg
            (fun _ => by simpa using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)))
            hloss hdloss_lip D hD (ermSol lam l2Reg loss D) hspec
          dsimp only at hc10
          have hshift : ν (Prod.mk D ⁻¹' E2ᶜ) =
              (outputPerturbMeasure d beta (ermSol lam l2Reg loss D))
                {f | ermObj lam l2Reg loss D f ≤ ermObj lam l2Reg loss D (ermSol lam l2Reg loss D) + optBd}ᶜ := by
            set fS := ermSol lam l2Reg loss D
            have hm_add : Measurable (fun b : EuclideanSpace ℝ (Fin d) => b + fS) := (continuous_id.add continuous_const).measurable
            have heq_m : outputPerturbMeasure d beta fS = ν.map (fun b => b + fS) := by
              ext S hS
              rw [MeasureTheory.Measure.map_apply hm_add hS]
              dsimp only [outputPerturbMeasure, ν]
              rw [MeasureTheory.withDensity_apply _ hS, MeasureTheory.withDensity_apply _ (hm_add hS)]
              simp only [sub_zero]
              have htr := MeasureTheory.lintegral_sub_right_eq_self
                (fun f => S.indicator (fun x => ENNReal.ofReal (outputPerturbDensity d beta (x - fS))) f)
                (-fS) (μ := MeasureTheory.volume)
              rw [← MeasureTheory.lintegral_indicator hS, ← htr, ← MeasureTheory.lintegral_indicator (hm_add hS)]
              refine MeasureTheory.lintegral_congr fun b => ?_
              have hbf : b - -fS = b + fS := by abel
              by_cases hb : b + fS ∈ S
              · rw [Set.indicator_of_mem (show b - -fS ∈ S by rwa [hbf]),
                  Set.indicator_of_mem (show b ∈ (fun x => x + fS) ⁻¹' S from hb), hbf, add_sub_cancel_right]
              · rw [Set.indicator_of_notMem (show b - -fS ∉ S by rwa [hbf]),
                  Set.indicator_of_notMem (show b ∉ (fun x => x + fS) ⁻¹' S from hb)]
            rw [heq_m, MeasureTheory.Measure.map_apply hm_add (by
              have : MeasurableSet (Prod.mk D ⁻¹' E2ᶜ) := (measurable_const.prodMk measurable_id) hE2_meas.compl
              have : (fun b => b + fS) ⁻¹' {f | ermObj lam l2Reg loss D f ≤ ermObj lam l2Reg loss D fS + optBd}ᶜ =
                  Prod.mk D ⁻¹' E2ᶜ := by ext b; simp [E2, alg1Out, fS, add_comm]
              exact by
                have hc_loss : Continuous loss := continuous_iff_continuousAt.mpr fun z => (hloss z).continuousAt
                have hc_o : Continuous (ermObj lam l2Reg loss D) :=
                  continuous_ermObj_comp lam hc_loss (fun _ => D) id continuous_const continuous_id
                exact (isClosed_le hc_o continuous_const).measurableSet.compl)]
            congr 1; ext b; simp [E2, alg1Out, fS, add_comm]
          rw [hshift]
          haveI : MeasureTheory.IsProbabilityMeasure (outputPerturbMeasure d beta (ermSol lam l2Reg loss D)) :=
            ⟨outputPerturbMeasure_univ d hbeta_pos _⟩
          have hcomp_eq : (outputPerturbMeasure d beta (ermSol lam l2Reg loss D)).real
                {f | ermObj lam l2Reg loss D f ≤ ermObj lam l2Reg loss D (ermSol lam l2Reg loss D) + optBd}ᶜ ≤ delta := by
            have hc_loss : Continuous loss := continuous_iff_continuousAt.mpr fun z => (hloss z).continuousAt
            have hc_o : Continuous (ermObj lam l2Reg loss D) :=
              continuous_ermObj_comp lam hc_loss (fun _ => D) id continuous_const continuous_id
            have hm_c : MeasurableSet
                {f | ermObj lam l2Reg loss D f ≤ ermObj lam l2Reg loss D (ermSol lam l2Reg loss D) + optBd}ᶜ :=
              (isClosed_le hc_o (continuous_const (y := ermObj lam l2Reg loss D (ermSol lam l2Reg loss D) + optBd))).measurableSet.compl
            have hu := MeasureTheory.measureReal_union disjoint_compl_right hm_c
              (μ := outputPerturbMeasure d beta (ermSol lam l2Reg loss D))
            rw [Set.union_compl_self, MeasureTheory.probReal_univ] at hu
            simp only [mul_one] at hc10
            change (outputPerturbMeasure d beta (ermSol lam l2Reg loss D)).real
              {f | ermObj lam l2Reg loss D f ≤ ermObj lam l2Reg loss D (ermSol lam l2Reg loss D) + optBd} ≥ 1 - delta at hc10
            linarith only [hu, hc10]
          rw [← ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal hcomp_eq
      _ = ENNReal.ofReal delta := by simp [MeasureTheory.lintegral_const, MeasureTheory.measure_univ]
  let goodOut : Set ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) :=
    {p | expectedLoss P loss (alg1Out lam loss p.1 p.2) ≤ expectedLoss P loss f0 + epsg}
  have hsub : goodOutᶜ ⊆ (Prod.fst ⁻¹' E1ᶜ) ∪ E2ᶜ := by
    intro p hp
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at hnot
    apply hp
    dsimp only [goodOut, Set.mem_setOf_eq]
    have h1 := hnot.1 (alg1Out lam loss p.1 p.2)
    have h2 : ermObj lam l2Reg loss p.1 (alg1Out lam loss p.1 p.2) ≤
        ermObj lam l2Reg loss p.1 (ermSol lam l2Reg loss p.1) + optBd := hnot.2
    have h3 := hfRtr_min f0
    have hreg0 : (lam / 2) * ‖f0‖ ^ 2 = epsg / 2 := by
      dsimp only [lam]; field_simp [hf0_pos.ne']
    have hnn_f : 0 ≤ (lam / 2) * ‖alg1Out lam loss p.1 p.2‖ ^ 2 := by positivity
    dsimp only [regExpectedLoss] at h1 h3
    have h2' : 2 * (ermObj lam l2Reg loss p.1 (alg1Out lam loss p.1 p.2) -
        ermObj lam l2Reg loss p.1 (ermSol lam l2Reg loss p.1)) ≤ 2 * optBd :=
      by linarith only [h2]
    calc expectedLoss P loss (alg1Out lam loss p.1 p.2)
        ≤ expectedLoss P loss (alg1Out lam loss p.1 p.2) +
            (lam / 2) * ‖alg1Out lam loss p.1 p.2‖ ^ 2 := le_add_of_nonneg_right hnn_f
      _ ≤ (expectedLoss P loss fRtr + (lam / 2) * ‖fRtr‖ ^ 2) +
            2 * optBd + 1000 * Real.log (1 / delta) / (lam * (n : ℝ)) := by
          linarith only [h1, h2']
      _ ≤ (expectedLoss P loss f0 + epsg / 2) +
            2 * optBd + 1000 * Real.log (1 / delta) / (lam * (n : ℝ)) := by
          have h3' : expectedLoss P loss fRtr + (lam / 2) * ‖fRtr‖ ^ 2 ≤
              expectedLoss P loss f0 + epsg / 2 := by rw [← hreg0]; exact h3
          linarith only [h3']
      _ ≤ expectedLoss P loss f0 + epsg := by linarith only [hopt_sum]
  have hbad_tot : (μn.prod ν) goodOutᶜ ≤ ENNReal.ofReal (2 * delta) := by
    calc (μn.prod ν) goodOutᶜ
        ≤ (μn.prod ν) (Prod.fst ⁻¹' E1ᶜ) + (μn.prod ν) E2ᶜ :=
          (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
      _ = μn E1ᶜ + (μn.prod ν) E2ᶜ := by
          rw [show Prod.fst ⁻¹' E1ᶜ = E1ᶜ ×ˢ Set.univ by ext ⟨a, b⟩; simp,
            MeasureTheory.Measure.prod_prod, MeasureTheory.measure_univ, mul_one]
      _ ≤ ENNReal.ofReal delta + ENNReal.ofReal delta := add_le_add hE1_bad hE2_bad
      _ = ENNReal.ofReal (2 * delta) := by rw [← ENNReal.ofReal_add hdelta.le hdelta.le]; congr 1; ring
  have hbad_real : (μn.prod ν).real goodOutᶜ ≤ 2 * delta := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_tot
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hgood_meas : MeasurableSet goodOut := by
    have hc_dl : Continuous dloss := hdloss_lip.continuous
    have hc_sol : Continuous (fun D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ => ermSol lam l2Reg loss D) :=
      ermSol_continuous_l2 hn hlam_pos hconv hloss hc_dl
    have hc_L : Continuous (expectedLoss P loss) :=
      continuous_expectedLoss_of_lip P hvalid hloss hlip
    exact (isClosed_le (hc_L.comp ((hc_sol.comp continuous_fst).add continuous_snd)) continuous_const).measurableSet
  have hu := MeasureTheory.measureReal_union disjoint_compl_right hgood_meas.compl (μ := μn.prod ν)
  rw [Set.union_compl_self, MeasureTheory.probReal_univ] at hu
  linarith

-- Shared utility lemma for Theorem 4 (and Corollary 6 Huber part 2):
-- Does NOT require ddloss at all, only ConvexOn + HasDerivAt + |dloss| <= 1!
lemma objAccuracy_general {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {epsg epsp delta c : ℝ}
    (hepsg : 0 < epsg) (hepsp : 0 < epsp) (hdelta : 0 < delta) (hdelta2 : delta < 1 / 2)
    (hc : 0 ≤ c)
    (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [MeasureTheory.IsProbabilityMeasure P]
    (hvalid : ∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1)
    {loss dloss : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ loss)
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (hlip : ∀ z, |dloss z| ≤ 1)
    (hcont_dloss : Continuous dloss)
    (f0 : EuclideanSpace ℝ (Fin d)) (hf0 : f0 ≠ 0)
    (hn_gt : (n : ℝ) > 20000 * max
      (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
      (max
        (c * ‖f0‖ ^ 2 / (epsg * epsp))
        ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp)))) :
    let lam : ℝ := epsg / ‖f0‖ ^ 2
    let beta : ℝ := objPerturbBeta n lam epsp c
    ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (outputPerturbMeasure d beta 0)).real
      {p | expectedLoss P loss (alg2Out lam epsp c loss p.1 p.2) ≤
        expectedLoss P loss f0 + epsg} ≥ 1 - 2 * delta := by
  intro lam beta
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hf0_pos : 0 < ‖f0‖ := norm_pos_iff.mpr hf0
  have hlam_pos : 0 < lam := by positivity
  have hlog_pos : 0 < Real.log (1 / delta) := Real.log_pos (by rw [one_lt_div hdelta]; linarith)
  have hlogd_pos : 0 < Real.log ((d : ℝ) / delta) :=
    Real.log_pos (by rw [one_lt_div hdelta]; linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd])
  have hn1 : 20000 * (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2) < (n : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hn_gt
  have hn2 : 20000 * (c * ‖f0‖ ^ 2 / (epsg * epsp)) < (n : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (by norm_num)) hn_gt
  have hn3 : 20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp)) < (n : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (by norm_num)) hn_gt
  -- Ensure epsp' >= epsp / 2 > 0, so delta_obj = 0 and beta = epsp' / 2 >= epsp / 4!
  have hepsp'_ge : epsp / 2 ≤ objPerturbEpsPrime n lam epsp c := by
    dsimp only [objPerturbEpsPrime]
    have hsq : 1 + 2 * c / ((n : ℝ) * lam) + c ^ 2 / ((n : ℝ) ^ 2 * lam ^ 2) =
        (1 + c / ((n : ℝ) * lam)) ^ 2 := by field_simp [hn_pos.ne', hlam_pos.ne']; ring
    rw [hsq, Real.log_pow]; push_cast
    have hlog_le : Real.log (1 + c / ((n : ℝ) * lam)) ≤ c / ((n : ℝ) * lam) := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 1 + c / ((n : ℝ) * lam) by positivity)
      linarith
    have hc_bd : c / ((n : ℝ) * lam) ≤ epsp / 4 := by
      have h1 : 4 * c * ‖f0‖ ^ 2 ≤ epsg * epsp * (n : ℝ) := by
        have := (div_lt_iff₀ (mul_pos hepsg hepsp)).mp
          (show 20000 * (c * ‖f0‖ ^ 2) / (epsg * epsp) < (n : ℝ) by simpa [mul_div_assoc] using hn2)
        nlinarith [mul_nonneg hc (sq_nonneg ‖f0‖)]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      dsimp only [lam]; field_simp [hf0_pos.ne']; linarith
    linarith
  have hepsp'_pos : 0 < objPerturbEpsPrime n lam epsp c := by linarith
  have hdelta_zero : objPerturbDelta n lam epsp c = 0 := by simp [objPerturbDelta, hepsp'_pos]
  have hbeta_eq : beta = objPerturbEpsPrime n lam epsp c / 2 := by
    dsimp only [beta, objPerturbBeta]; simp [hepsp'_pos]
  have hbeta_ge : epsp / 4 ≤ beta := by linarith
  have hbeta_pos : 0 < beta := by linarith
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => P)
  let ν := outputPerturbMeasure d beta 0
  haveI : MeasureTheory.IsProbabilityMeasure μn := inferInstance
  haveI : MeasureTheory.IsProbabilityMeasure ν := ⟨outputPerturbMeasure_univ d hbeta_pos 0⟩
  obtain ⟨fRtr, hfRtr_min, hE1_bad⟩ := sridharan_fast_rate hn hlam_pos hdelta hdelta2 P hvalid hconv hloss hlip
  let E1 : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {D | ∀ f, regExpectedLoss lam P loss f - regExpectedLoss lam P loss fRtr ≤
      2 * (ermObj lam l2Reg loss D f - ermObj lam l2Reg loss D (ermSol lam l2Reg loss D)) +
        1000 * Real.log (1 / delta) / (lam * (n : ℝ))}
  set optBd : ℝ := 16 * (d : ℝ) ^ 2 * (Real.log ((d : ℝ) / delta)) ^ 2 /
    (lam * (n : ℝ) ^ 2 * epsp ^ 2)
  set rB : ℝ := (d : ℝ) * (1 / beta) * Real.log ((d : ℝ) / delta)
  let E2 : Set ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) :=
    {p | ‖p.2‖ < rB}
  have hE2_bad : (μn.prod ν) E2ᶜ ≤ ENNReal.ofReal delta := by
    have hpre : E2ᶜ = Set.univ ×ˢ {b : EuclideanSpace ℝ (Fin d) | ¬ ‖b‖ < rB} := by
      ext ⟨D, b⟩; simp [E2]
    rw [hpre, MeasureTheory.Measure.prod_prod, MeasureTheory.measure_univ, one_mul]
    have hgam := (aux_prove_claim_9 d hd (1 / beta) delta (one_div_pos.mpr hbeta_pos) hdelta).2.2
    have hnorm_map := outputPerturbMeasure_norm_eq_gamma hd hbeta_pos
    have hgood_eq : ν.real {b | ‖b‖ < rB} = (gammaMeasure d (1 / beta)).real (Set.Iio rB) := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, ← hnorm_map,
        MeasureTheory.Measure.map_apply continuous_norm.measurable measurableSet_Iio]
      rfl
    have hcomp := MeasureTheory.measureReal_union (μ := ν)
      (s₁ := {b : EuclideanSpace ℝ (Fin d) | ‖b‖ < rB})
      (s₂ := {b : EuclideanSpace ℝ (Fin d) | ‖b‖ < rB}ᶜ)
      disjoint_compl_right
      (isOpen_lt continuous_norm continuous_const).measurableSet.compl
    rw [Set.union_compl_self, MeasureTheory.probReal_univ] at hcomp
    have hle : ν.real {b | ¬ ‖b‖ < rB} ≤ delta := by
      change ν.real {b | ‖b‖ < rB}ᶜ ≤ delta
      linarith only [hgam, hgood_eq, hcomp]
    rw [← ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hle
  -- Deterministic bound: when ||b|| < rB, J(alg2Out D b, D) - J(f*, D) <= ||b||^2 / (n^2 * lam) <= optBd
  have hobj_gap : ∀ (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (b : EuclideanSpace ℝ (Fin d)), ‖b‖ < rB →
      ermObj lam l2Reg loss D (alg2Out lam epsp c loss D b) -
        ermObj lam l2Reg loss D (ermSol lam l2Reg loss D) ≤ optBd := by
    intro D b hb
    set fS := ermSol lam l2Reg loss D
    set fP := alg2Out lam epsp c loss D b
    have hfS_min : ∀ w, ermObj lam l2Reg loss D fS ≤ ermObj lam l2Reg loss D w := by
      have hex := stronglyConvex_existsUnique_min hlam_pos
        (fun f => ermObj_hasGradientAt lam hasGradientAt_l2Reg hloss D f)
        (ermObj_stronglyConvex hlam_pos stronglyConvex_l2Reg hconv D)
      dsimp only [fS, ermSol]; rw [dif_pos hex]; exact (Classical.choose_spec hex).1
    have hfP_min : ∀ w, objPerturbObj lam 0 l2Reg loss D b fP ≤ objPerturbObj lam 0 l2Reg loss D b w := by
      have hbij := objPerturb_bijection hn hlam_pos le_rfl hasGradientAt_l2Reg
        stronglyConvex_l2Reg hconv hloss D b
      obtain ⟨f0', ⟨_, hm0⟩, hu0⟩ := hbij
      have hex : ∃! f, ∀ w, objPerturbObj lam 0 l2Reg loss D b f ≤ objPerturbObj lam 0 l2Reg loss D b w :=
        ⟨f0', hm0, fun y hy => by
          have hg0 := grad_eq_zero_of_isMin (objPerturb_hasGradientAt hn lam 0 hasGradientAt_l2Reg hloss D b y) hy
          have hsub0 := (smul_eq_zero.mp hg0).resolve_left (one_div_pos.mpr hn_pos).ne'
          exact hu0 y ⟨(sub_eq_zero.mp hsub0).symm, hy⟩⟩
      dsimp only [fP, alg2Out, objPerturbSol]; rw [hdelta_zero, dif_pos hex]
      exact (Classical.choose_spec hex).1
    have hdiff_opt : ermObj lam l2Reg loss D fP - ermObj lam l2Reg loss D fS ≤
        (1 / (n : ℝ)) * inner ℝ b (fS - fP) := by
      have h := hfP_min fS
      dsimp only [objPerturbObj] at h
      simp only [zero_div, zero_mul, add_zero] at h
      rw [inner_sub_right]; linarith
    have hsens : ‖fS - fP‖ ≤ ‖b‖ / ((n : ℝ) * lam) := by
      have hpt := sensitivity_pointwise hlam_pos
        (fun f => ermObj_hasGradientAt lam hasGradientAt_l2Reg hloss D f)
        (fun f => hasGradientAt_const_mul_fn (1 / (n : ℝ))
          (by rw [hasGradientAt_iff_hasFDerivAt]
              exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) b).hasFDerivAt))
        (ermObj_stronglyConvex hlam_pos stronglyConvex_l2Reg hconv D)
        hfS_min
        (fun f => by have := hfP_min f; dsimp only [objPerturbObj] at this; simpa using this)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn_pos)] at hpt
      calc ‖fS - fP‖ ≤ 1 / lam * (1 / (n : ℝ) * ‖b‖) := hpt
        _ = ‖b‖ / ((n : ℝ) * lam) := by ring
    have hcs : ermObj lam l2Reg loss D fP - ermObj lam l2Reg loss D fS ≤
        ‖b‖ ^ 2 / (lam * (n : ℝ) ^ 2) := by
      calc ermObj lam l2Reg loss D fP - ermObj lam l2Reg loss D fS
          ≤ (1 / (n : ℝ)) * (‖b‖ * ‖fS - fP‖) :=
            hdiff_opt.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity))
        _ ≤ (1 / (n : ℝ)) * (‖b‖ * (‖b‖ / ((n : ℝ) * lam))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsens (norm_nonneg b)) (by positivity)
        _ = ‖b‖ ^ 2 / (lam * (n : ℝ) ^ 2) := by ring
    have hrB_le : rB ≤ 4 * (d : ℝ) * Real.log ((d : ℝ) / delta) / epsp := by
      dsimp only [rB]
      have hinv : 1 / beta ≤ 4 / epsp := by
        rw [div_le_div_iff₀ hbeta_pos hepsp]; linarith
      calc (d : ℝ) * (1 / beta) * Real.log ((d : ℝ) / delta)
          ≤ (d : ℝ) * (4 / epsp) * Real.log ((d : ℝ) / delta) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hd_pos.le) hlogd_pos.le
        _ = 4 * (d : ℝ) * Real.log ((d : ℝ) / delta) / epsp := by ring
    have hsq_b : ‖b‖ ^ 2 ≤ (4 * (d : ℝ) * Real.log ((d : ℝ) / delta) / epsp) ^ 2 := by
      nlinarith [norm_nonneg b, hb.le, hrB_le]
    calc ermObj lam l2Reg loss D fP - ermObj lam l2Reg loss D fS
        ≤ (4 * (d : ℝ) * Real.log ((d : ℝ) / delta) / epsp) ^ 2 / (lam * (n : ℝ) ^ 2) :=
          hcs.trans (div_le_div_of_nonneg_right hsq_b (by positivity))
      _ = optBd := by dsimp only [optBd]; field_simp [hlam_pos.ne', hn_pos.ne', hepsp.ne']; ring
  have hterm_sss : 1000 * Real.log (1 / delta) / (lam * (n : ℝ)) ≤ epsg / 4 := by
    have h1 := (div_lt_iff₀ (pow_pos hepsg 2)).mp
      (show 20000 * (‖f0‖ ^ 2 * Real.log (1 / delta)) / epsg ^ 2 < (n : ℝ) by
        rw [mul_div_assoc]; exact hn1)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    dsimp only [lam]; field_simp [hf0_pos.ne']; nlinarith
  have hterm_opt : 2 * optBd ≤ epsg / 4 := by
    have hsimp : 2 * optBd = 32 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖) ^ 2 /
        (epsg * (n : ℝ) ^ 2 * epsp ^ 2) := by
      dsimp only [optBd, lam]; field_simp [hepsg.ne', hepsp.ne', hn_pos.ne', hf0_pos.ne']; ring
    rw [hsimp, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h3 : (d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ < (n : ℝ) * (epsg * epsp) / 20000 := by
      have := (div_lt_iff₀ (mul_pos hepsg hepsp)).mp
        (show 20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖) / (epsg * epsp) < (n : ℝ) by
          simpa [mul_div_assoc] using hn3)
      linarith
    have hsq : ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖) ^ 2 ≤
        ((n : ℝ) * (epsg * epsp)) ^ 2 / (20000 : ℝ) ^ 2 := by
      nlinarith [mul_pos (mul_pos hd_pos hlogd_pos) hf0_pos]
    nlinarith [sq_nonneg (n : ℝ), sq_nonneg epsp, sq_nonneg epsg]
  let goodOut : Set ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) :=
    {p | expectedLoss P loss (alg2Out lam epsp c loss p.1 p.2) ≤ expectedLoss P loss f0 + epsg}
  have hsub : goodOutᶜ ⊆ (Prod.fst ⁻¹' E1ᶜ) ∪ E2ᶜ := by
    intro p hp
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at hnot
    apply hp
    dsimp only [goodOut, Set.mem_setOf_eq]
    have h1 : regExpectedLoss lam P loss (alg2Out lam epsp c loss p.1 p.2) -
        regExpectedLoss lam P loss fRtr ≤
        2 * (ermObj lam l2Reg loss p.1 (alg2Out lam epsp c loss p.1 p.2) -
          ermObj lam l2Reg loss p.1 (ermSol lam l2Reg loss p.1)) +
          1000 * Real.log (1 / delta) / (lam * (n : ℝ)) :=
      hnot.1 (alg2Out lam epsp c loss p.1 p.2)
    have h2 : ermObj lam l2Reg loss p.1 (alg2Out lam epsp c loss p.1 p.2) -
        ermObj lam l2Reg loss p.1 (ermSol lam l2Reg loss p.1) ≤ optBd :=
      hobj_gap p.1 p.2 hnot.2
    have h3 : regExpectedLoss lam P loss fRtr ≤ regExpectedLoss lam P loss f0 := hfRtr_min f0
    have hreg0 : (lam / 2) * ‖f0‖ ^ 2 = epsg / 2 := by dsimp only [lam]; field_simp [hf0_pos.ne']
    have hnn_f : 0 ≤ (lam / 2) * ‖alg2Out lam epsp c loss p.1 p.2‖ ^ 2 := by positivity
    have hstep1 : expectedLoss P loss (alg2Out lam epsp c loss p.1 p.2) +
        (lam / 2) * ‖alg2Out lam epsp c loss p.1 p.2‖ ^ 2 ≤
        expectedLoss P loss fRtr + (lam / 2) * ‖fRtr‖ ^ 2 +
          2 * optBd + 1000 * Real.log (1 / delta) / (lam * (n : ℝ)) := by
      dsimp only [regExpectedLoss] at h1; linarith only [h1, h2]
    have hstep2 : expectedLoss P loss fRtr + (lam / 2) * ‖fRtr‖ ^ 2 ≤
        expectedLoss P loss f0 + epsg / 2 := by
      dsimp only [regExpectedLoss] at h3; linarith only [h3, hreg0]
    have hadd_tail : epsg / 2 + 2 * optBd + 1000 * Real.log (1 / delta) / (lam * (n : ℝ)) ≤ epsg := by
      linarith only [hterm_sss, hterm_opt]
    calc expectedLoss P loss (alg2Out lam epsp c loss p.1 p.2)
        ≤ expectedLoss P loss (alg2Out lam epsp c loss p.1 p.2) +
            (lam / 2) * ‖alg2Out lam epsp c loss p.1 p.2‖ ^ 2 := le_add_of_nonneg_right hnn_f
      _ ≤ expectedLoss P loss fRtr + (lam / 2) * ‖fRtr‖ ^ 2 +
            2 * optBd + 1000 * Real.log (1 / delta) / (lam * (n : ℝ)) := hstep1
      _ ≤ expectedLoss P loss f0 + epsg / 2 +
            2 * optBd + 1000 * Real.log (1 / delta) / (lam * (n : ℝ)) := by
          linarith only [hstep2]
      _ ≤ expectedLoss P loss f0 + epsg := by linarith only [hadd_tail]
  have hbad_tot : (μn.prod ν) goodOutᶜ ≤ ENNReal.ofReal (2 * delta) := by
    calc (μn.prod ν) goodOutᶜ
        ≤ (μn.prod ν) (Prod.fst ⁻¹' E1ᶜ) + (μn.prod ν) E2ᶜ :=
          (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
      _ = μn E1ᶜ + (μn.prod ν) E2ᶜ := by
          rw [show Prod.fst ⁻¹' E1ᶜ = E1ᶜ ×ˢ Set.univ by ext ⟨a, b⟩; simp,
            MeasureTheory.Measure.prod_prod, MeasureTheory.measure_univ, mul_one]
      _ ≤ ENNReal.ofReal delta + ENNReal.ofReal delta := add_le_add hE1_bad hE2_bad
      _ = ENNReal.ofReal (2 * delta) := by rw [← ENNReal.ofReal_add hdelta.le hdelta.le]; congr 1; ring
  have hbad_real : (μn.prod ν).real goodOutᶜ ≤ 2 * delta := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_tot
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hgood_meas : MeasurableSet goodOut := by
    have hc_alg2 : Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) =>
        alg2Out lam epsp c loss p.1 p.2) := by
      dsimp only [alg2Out]; rw [hdelta_zero]
      exact objPerturbSol_continuous_joint_l2 hn hlam_pos le_rfl hconv hloss hcont_dloss
    have hc_L : Continuous (expectedLoss P loss) :=
      continuous_expectedLoss_of_lip P hvalid hloss hlip
    exact (isClosed_le (hc_L.comp hc_alg2) continuous_const).measurableSet
  have hu := MeasureTheory.measureReal_union disjoint_compl_right hgood_meas.compl (μ := μn.prod ν)
  rw [Set.union_compl_self, MeasureTheory.probReal_univ] at hu
  linarith

theorem aux_prove_claim_13 : aux_claim_13 := by
  refine ⟨20000, by norm_num, ?_⟩
  intro d n hd hn epsg epsp delta c hepsg hepsp hdelta hdelta2 hc P _ hvalid
    loss dloss ddloss hconv hloss hddloss hlip _ f0 hf0 hn_gt
  have hc_dl : Continuous dloss := continuous_iff_continuousAt.mpr fun z => (hddloss z).continuousAt
  exact objAccuracy_general hd hn hepsg hepsp hdelta hdelta2 hc P hvalid
    hconv hloss hlip hc_dl f0 hf0 hn_gt

-- Log scaling helper for Corollary 5 & 6 (delta' = delta / 2)
lemma log_half_le_two_log {x delta : ℝ} (hx : 1 ≤ x) (hdelta : 0 < delta) (hdelta2 : delta < 1 / 2) :
    Real.log (x / (delta / 2)) ≤ 2 * Real.log (x / delta) := by
  have hpos : 0 < x / delta := div_pos (by linarith) hdelta
  have hgt2 : 2 < x / delta := by rw [lt_div_iff₀ hdelta]; linarith
  have heq : x / (delta / 2) = 2 * (x / delta) := by ring
  rw [heq, Real.log_mul (by norm_num) hpos.ne']
  have : Real.log 2 < Real.log (x / delta) := Real.log_lt_log (by norm_num) hgt2
  linarith

theorem aux_prove_claim_14 : aux_claim_14 := by
  obtain ⟨C1, hC1, hT3⟩ := aux_prove_claim_11
  obtain ⟨C2, hC2, hT4⟩ := aux_prove_claim_13
  obtain ⟨hconv, hd1, hd2, hlip1, hlip2, _⟩ := lrLoss_props
  have hd1_lip : LipschitzWith (1 / 4 : ℝ).toNNReal (fun z => -1 / (1 + Real.exp z)) := by
    intro a b
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hd2 z).differentiableAt)
      (fun z _ => by rw [(hd2 z).deriv, Real.norm_eq_abs]; exact hlip2 z)
      convex_univ (Set.mem_univ b) (Set.mem_univ a)
    simpa [Real.norm_eq_abs] using hmvt
  refine ⟨⟨2 * C1, by positivity, ?_⟩, ⟨2 * C2, by positivity, ?_⟩⟩
  · intro d n hd hn epsg epsp delta hepsg hepsg1 hepsp hdelta hdelta2 P _ hvalid f0 hf0 hn_gt
    dsimp only
    have hl1 := log_half_le_two_log le_rfl hdelta hdelta2
    have hl2 := log_half_le_two_log (show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast Nat.succ_le_of_lt hd) hdelta hdelta2
    have hsqrt_le : Real.sqrt (1 / 4 : ℝ) ≤ 1 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hn_t3 : (n : ℝ) > C1 * max
        (‖f0‖ ^ 2 * Real.log (1 / (delta / 2)) / epsg ^ 2)
        (max
          ((d : ℝ) * Real.log ((d : ℝ) / (delta / 2)) * ‖f0‖ / (epsg * epsp))
          ((d : ℝ) * Real.log ((d : ℝ) / (delta / 2)) * Real.sqrt (1 / 4) * ‖f0‖ ^ 2 /
            (epsg ^ ((3 : ℝ) / 2) * epsp))) := by
      refine lt_of_le_of_lt ?_ hn_gt
      rw [show 2 * C1 * max _ _ = C1 * (2 * max _ _) by ring]
      refine mul_le_mul_of_nonneg_left (max_le ?_ (max_le ?_ ?_)) hC1.le
      · have h1 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hl1 (sq_nonneg ‖f0‖)) (sq_nonneg epsg)
        exact h1.trans (by
          calc _ = 2 * (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2) := by ring
            _ ≤ 2 * max _ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      · have h2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg d)) (norm_nonneg f0))
          (by positivity : 0 ≤ epsg * epsp)
        exact h2.trans (by
          calc _ = 2 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp)) := by ring
            _ ≤ 2 * max _ _ := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (by norm_num))
      · have h3 : (d : ℝ) * Real.log ((d : ℝ) / (delta / 2)) * Real.sqrt (1 / 4) * ‖f0‖ ^ 2 /
            (epsg ^ ((3 : ℝ) / 2) * epsp) ≤
          2 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ ^ 2 / (epsg ^ ((3 : ℝ) / 2) * epsp)) := by
          have : Real.log ((d : ℝ) / (delta / 2)) * Real.sqrt (1 / 4) ≤ 2 * Real.log ((d : ℝ) / delta) := by
            have hld : 0 ≤ Real.log ((d : ℝ) / delta) :=
              Real.log_nonneg (by rw [one_le_div hdelta]; linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd])
            nlinarith
          have hnum := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg d)) (sq_nonneg ‖f0‖)
          calc (d : ℝ) * Real.log ((d : ℝ) / (delta / 2)) * Real.sqrt (1 / 4) * ‖f0‖ ^ 2 /
                (epsg ^ ((3 : ℝ) / 2) * epsp)
              = (d : ℝ) * (Real.log ((d : ℝ) / (delta / 2)) * Real.sqrt (1 / 4)) * ‖f0‖ ^ 2 /
                (epsg ^ ((3 : ℝ) / 2) * epsp) := by ring
            _ ≤ (d : ℝ) * (2 * Real.log ((d : ℝ) / delta)) * ‖f0‖ ^ 2 /
                (epsg ^ ((3 : ℝ) / 2) * epsp) :=
              div_le_div_of_nonneg_right hnum (by positivity)
            _ = 2 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ ^ 2 /
                (epsg ^ ((3 : ℝ) / 2) * epsp)) := by ring
        exact h3.trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (by norm_num))
    have hres := hT3 d n hd hn epsg epsp (delta / 2) (1 / 4) hepsg hepsg1 hepsp (by linarith)
      (by linarith) (by norm_num) P hvalid lrLoss _ hconv hd1 hlip1 hd1_lip f0 hf0 hn_t3
    simpa [show 2 * (delta / 2) = delta by ring] using hres
  · intro d n hd hn epsg epsp delta hepsg hepsp hdelta hdelta2 P _ hvalid f0 hf0 hn_gt
    dsimp only
    have hl1 := log_half_le_two_log le_rfl hdelta hdelta2
    have hl2 := log_half_le_two_log (show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast Nat.succ_le_of_lt hd) hdelta hdelta2
    have hn_t4 : (n : ℝ) > C2 * max
        (‖f0‖ ^ 2 * Real.log (1 / (delta / 2)) / epsg ^ 2)
        (max
          ((1 / 4 : ℝ) * ‖f0‖ ^ 2 / (epsg * epsp))
          ((d : ℝ) * Real.log ((d : ℝ) / (delta / 2)) * ‖f0‖ / (epsg * epsp))) := by
      refine lt_of_le_of_lt ?_ hn_gt
      rw [show 2 * C2 * max _ _ = C2 * (2 * max _ _) by ring]
      refine mul_le_mul_of_nonneg_left (max_le ?_ (max_le ?_ ?_)) hC2.le
      · have h1 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hl1 (sq_nonneg ‖f0‖)) (sq_nonneg epsg)
        exact h1.trans (by
          calc _ = 2 * (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2) := by ring
            _ ≤ 2 * max _ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      · have h2 : (1 / 4 : ℝ) * ‖f0‖ ^ 2 / (epsg * epsp) ≤ 2 * (‖f0‖ ^ 2 / (epsg * epsp)) := by
          have hnn : 0 ≤ ‖f0‖ ^ 2 / (epsg * epsp) := by positivity
          have heq : (1 / 4 : ℝ) * ‖f0‖ ^ 2 / (epsg * epsp) = (1 / 4 : ℝ) * (‖f0‖ ^ 2 / (epsg * epsp)) := by ring
          rw [heq]; linarith
        exact h2.trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (by norm_num))
      · have h3 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg d)) (norm_nonneg f0))
          (by positivity : 0 ≤ epsg * epsp)
        exact h3.trans (by
          calc _ = 2 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp)) := by ring
            _ ≤ 2 * max _ _ := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (by norm_num))
    have hres := hT4 d n hd hn epsg epsp (delta / 2) (1 / 4) hepsg hepsp (by linarith)
      (by linarith) (by norm_num) P hvalid lrLoss _ _ hconv hd1 hd2 hlip1 hlip2 f0 hf0 hn_t4
    simpa [show 2 * (delta / 2) = delta by ring] using hres

theorem aux_prove_claim_15 : aux_claim_15 := by
  obtain ⟨C1, hC1, hT3⟩ := aux_prove_claim_11
  refine ⟨⟨2 * C1, by positivity, ?_⟩, ⟨40000, by norm_num, ?_⟩⟩
  · intro d n hd hn epsg epsp delta h hepsg hepsg1 hepsp hdelta hdelta2 hh P _ hvalid f0 hf0 hn_gt
    dsimp only
    obtain ⟨hconv, hd1, hlip1, hlip_d1, _⟩ := huberLoss_props hh
    have hl1 := log_half_le_two_log le_rfl hdelta hdelta2
    have hl2 := log_half_le_two_log (show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast Nat.succ_le_of_lt hd) hdelta hdelta2
    have hsq_le : Real.sqrt (1 / (2 * h)) ≤ 1 / Real.sqrt h := by
      rw [one_div, Real.sqrt_inv, one_div]
      exact inv_anti₀ (Real.sqrt_pos.mpr hh) (Real.sqrt_le_sqrt (by linarith))
    have hn_t3 : (n : ℝ) > C1 * max
        (‖f0‖ ^ 2 * Real.log (1 / (delta / 2)) / epsg ^ 2)
        (max
          ((d : ℝ) * Real.log ((d : ℝ) / (delta / 2)) * ‖f0‖ / (epsg * epsp))
          ((d : ℝ) * Real.log ((d : ℝ) / (delta / 2)) * Real.sqrt (1 / (2 * h)) * ‖f0‖ ^ 2 /
            (epsg ^ ((3 : ℝ) / 2) * epsp))) := by
      refine lt_of_le_of_lt ?_ hn_gt
      rw [show 2 * C1 * max _ _ = C1 * (2 * max _ _) by ring]
      refine mul_le_mul_of_nonneg_left (max_le ?_ (max_le ?_ ?_)) hC1.le
      · have h1 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hl1 (sq_nonneg ‖f0‖)) (sq_nonneg epsg)
        exact h1.trans (by
          calc _ = 2 * (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2) := by ring
            _ ≤ 2 * max _ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      · have h2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg d)) (norm_nonneg f0))
          (by positivity : 0 ≤ epsg * epsp)
        exact h2.trans (by
          calc _ = 2 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp)) := by ring
            _ ≤ 2 * max _ _ := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (by norm_num))
      · have h3 : (d : ℝ) * Real.log ((d : ℝ) / (delta / 2)) * Real.sqrt (1 / (2 * h)) * ‖f0‖ ^ 2 /
            (epsg ^ ((3 : ℝ) / 2) * epsp) ≤
          2 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ ^ 2 /
            (Real.sqrt h * epsg ^ ((3 : ℝ) / 2) * epsp)) := by
          have hld : 0 ≤ Real.log ((d : ℝ) / delta) :=
            Real.log_nonneg (by rw [one_le_div hdelta]; linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast Nat.succ_le_of_lt hd])
          have hnum := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul hl2 hsq_le (Real.sqrt_nonneg _) (by linarith))
              (Nat.cast_nonneg d)) (sq_nonneg ‖f0‖)
          calc (d : ℝ) * Real.log ((d : ℝ) / (delta / 2)) * Real.sqrt (1 / (2 * h)) * ‖f0‖ ^ 2 /
                (epsg ^ ((3 : ℝ) / 2) * epsp)
              = (d : ℝ) * (Real.log ((d : ℝ) / (delta / 2)) * Real.sqrt (1 / (2 * h))) * ‖f0‖ ^ 2 /
                (epsg ^ ((3 : ℝ) / 2) * epsp) := by ring
            _ ≤ (d : ℝ) * (2 * Real.log ((d : ℝ) / delta) * (1 / Real.sqrt h)) * ‖f0‖ ^ 2 /
                (epsg ^ ((3 : ℝ) / 2) * epsp) :=
              div_le_div_of_nonneg_right hnum (by positivity)
            _ = 2 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ ^ 2 /
                (Real.sqrt h * epsg ^ ((3 : ℝ) / 2) * epsp)) := by ring
        exact h3.trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (by norm_num))
    have hres := hT3 d n hd hn epsg epsp (delta / 2) (1 / (2 * h)) hepsg hepsg1 hepsp (by linarith)
      (by linarith) (by positivity) P hvalid (huberLoss h) _ hconv hd1 hlip1 hlip_d1 f0 hf0 hn_t3
    simpa [show 2 * (delta / 2) = delta by ring] using hres
  · intro d n hd hn epsg epsp delta h hepsg hepsp hdelta hdelta2 hh P _ hvalid f0 hf0 hn_gt
    dsimp only
    obtain ⟨hconv, hd1, hlip1, hlip_d1, _⟩ := huberLoss_props hh
    have hl1 := log_half_le_two_log le_rfl hdelta hdelta2
    have hl2 := log_half_le_two_log (show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast Nat.succ_le_of_lt hd) hdelta hdelta2
    have hn_c : ∀ c : ℝ, 0 ≤ c → c ≤ 1 / h →
        (n : ℝ) > 20000 * max
          (‖f0‖ ^ 2 * Real.log (1 / (delta / 2)) / epsg ^ 2)
          (max
            (c * ‖f0‖ ^ 2 / (epsg * epsp))
            ((d : ℝ) * Real.log ((d : ℝ) / (delta / 2)) * ‖f0‖ / (epsg * epsp))) := by
      intro c hc0 hch
      refine lt_of_le_of_lt ?_ hn_gt
      rw [show (40000 : ℝ) * max _ _ = 20000 * (2 * max _ _) by ring]
      refine mul_le_mul_of_nonneg_left (max_le ?_ (max_le ?_ ?_)) (by norm_num)
      · have h1 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hl1 (sq_nonneg ‖f0‖)) (sq_nonneg epsg)
        exact h1.trans (by
          calc _ = 2 * (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2) := by ring
            _ ≤ 2 * max _ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      · have h2 : c * ‖f0‖ ^ 2 / (epsg * epsp) ≤ 2 * (‖f0‖ ^ 2 / (h * epsg * epsp)) := by
          have : c * ‖f0‖ ^ 2 / (epsg * epsp) ≤ (1 / h) * ‖f0‖ ^ 2 / (epsg * epsp) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hch (sq_nonneg ‖f0‖)) (by positivity)
          have heq : (1 / h) * ‖f0‖ ^ 2 / (epsg * epsp) = ‖f0‖ ^ 2 / (h * epsg * epsp) := by ring
          have hnn : 0 ≤ ‖f0‖ ^ 2 / (h * epsg * epsp) := by positivity
          linarith
        exact h2.trans (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (by norm_num))
      · have h3 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg d)) (norm_nonneg f0))
          (by positivity : 0 ≤ epsg * epsp)
        exact h3.trans (by
          calc _ = 2 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp)) := by ring
            _ ≤ 2 * max _ _ := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (by norm_num))
    refine ⟨?_, fun hh1 => ?_⟩
    · have hres := objAccuracy_general hd hn hepsg hepsp (by linarith : 0 < delta / 2)
        (by linarith) (by positivity) P hvalid hconv hd1 hlip1 hlip_d1.continuous f0 hf0
        (hn_c (1 / (2 * h)) (by positivity) (div_le_div_of_nonneg_left zero_le_one hh (by linarith)))
      simpa [show 2 * (delta / 2) = delta by ring] using hres
    · have hres := objAccuracy_general hd hn hepsg hepsp (by linarith : 0 < delta / 2)
        (by linarith) (by norm_num) P hvalid hconv hd1 hlip1 hlip_d1.continuous f0 hf0
        (hn_c (1 / 4) (by norm_num) (by rw [le_div_iff₀ hh]; linarith))
      simpa [show 2 * (delta / 2) = delta by ring] using hres

-- ============================================================================
-- Section I: Block 6 - Verified Genuine Erratum Refutations (aux_claim_12, aux_claim_16)
-- ============================================================================

-- Refutation of Lemma 5 (lem:trainerrorobj) as printed:
-- Algorithm 2 draws ||b|| ~ Gamma(d, 2 / epsp'), NOT Gamma(d, 2 / epsp).
-- Witness: n=1, d=1, lam=1, eps=1, delta=exp(-1), c=exp(0.4999)-1 (so epsp'=0.0002),
-- N(f)=(1/2)||f||^2, loss(z)=log(1+exp(-4cz))/(4c) (convex, C^inf, |loss'|<=1, sup|loss''|=c),
-- D = [(0, 1)]. Then P(J(f_priv) <= J(f*) + 4) = 1 - exp(-sqrt(2) * 0.0002) < 1 - exp(-1).

-- === MODULE: M12_Base.lean ===
theorem aux_refute_claim_12 : ¬ aux_claim_12 := by
  intro hclaim
  let c : ℝ := Real.exp (0.4999 : ℝ) - 1
  have hc_pos : 0 < c := by
    dsimp only [c]; linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 0.4999)]
  have hepsp'_eq : objPerturbEpsPrime 1 1 1 c = 0.0002 := by
    dsimp only [objPerturbEpsPrime]
    have hsq : 1 + 2 * c / ((1 : ℕ) * (1 : ℝ)) + c ^ 2 / (((1 : ℕ) : ℝ) ^ 2 * (1 : ℝ) ^ 2) =
        (1 + c) ^ 2 := by push_cast; ring
    rw [hsq]
    have h1c : 1 + c = Real.exp (0.4999 : ℝ) := by dsimp only [c]; ring
    rw [h1c, ← Real.exp_nat_mul, Real.log_exp]; norm_num
  have hepsp'_pos : 0 < objPerturbEpsPrime 1 1 1 c := by rw [hepsp'_eq]; norm_num
  let loss (z : ℝ) : ℝ := Real.log (1 + Real.exp (-4 * c * z)) / (4 * c)
  let dloss (z : ℝ) : ℝ := -1 / (1 + Real.exp (4 * c * z))
  let ddloss (z : ℝ) : ℝ := 4 * c * Real.exp (4 * c * z) / (1 + Real.exp (4 * c * z)) ^ 2
  obtain ⟨hlr_conv, hlr_d1, hlr_d2, hlr_l1, hlr_l2, _⟩ := lrLoss_props
  have hloss_eq : ∀ z, loss z = lrLoss (4 * c * z) / (4 * c) := fun z => by
    dsimp only [loss, lrLoss]; congr 2; ring
  have hd1 : ∀ z, HasDerivAt loss (dloss z) z := fun z => by
    have h1 : HasDerivAt (fun t : ℝ => lrLoss (4 * c * t) / (4 * c))
        ((-1 / (1 + Real.exp (4 * c * z))) * (4 * c * 1) / (4 * c)) z :=
      ((hlr_d1 (4 * c * z)).comp z ((hasDerivAt_id z).const_mul (4 * c))).div_const (4 * c)
    have hfn : (fun t : ℝ => lrLoss (4 * c * t) / (4 * c)) = loss := funext fun t => (hloss_eq t).symm
    rw [hfn] at h1
    exact h1.congr_deriv (by dsimp only [dloss]; field_simp [hc_pos.ne'])
  have hd2 : ∀ z, HasDerivAt dloss (ddloss z) z := fun z => by
    have h1 : HasDerivAt (fun t : ℝ => -1 / (1 + Real.exp (4 * c * t)))
        ((Real.exp (4 * c * z) / (1 + Real.exp (4 * c * z)) ^ 2) * (4 * c * 1)) z :=
      (hlr_d2 (4 * c * z)).comp z ((hasDerivAt_id z).const_mul (4 * c))
    exact h1.congr_deriv (by dsimp only [ddloss]; ring)
  have hconv : ConvexOn ℝ Set.univ loss := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    rw [hloss_eq, hloss_eq, hloss_eq]
    have h := hlr_conv.2 (Set.mem_univ (4 * c * x)) (Set.mem_univ (4 * c * y)) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    have harg : 4 * c * (a * x + b * y) = a * (4 * c * x) + b * (4 * c * y) := by ring
    rw [harg]
    calc lrLoss (a * (4 * c * x) + b * (4 * c * y)) / (4 * c)
        ≤ (a * lrLoss (4 * c * x) + b * lrLoss (4 * c * y)) / (4 * c) :=
          div_le_div_of_nonneg_right h (by positivity)
      _ = a * (lrLoss (4 * c * x) / (4 * c)) + b * (lrLoss (4 * c * y) / (4 * c)) := by ring
  have hlip1 : ∀ z, |dloss z| ≤ 1 := fun z => hlr_l1 (4 * c * z)
  have hlip2 : ∀ z, |ddloss z| ≤ c := fun z => by
    have h := hlr_l2 (4 * c * z)
    dsimp only [ddloss]
    rw [show 4 * c * Real.exp (4 * c * z) / (1 + Real.exp (4 * c * z)) ^ 2 =
        4 * c * (Real.exp (4 * c * z) / (1 + Real.exp (4 * c * z)) ^ 2) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < 4 * c)]
    nlinarith
  let D : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ := fun _ => (0, 1)
  have hD : validDataset D := fun _ => by simp [D]
  have hfStar : ∀ f, ermObj 1 l2Reg loss D 0 ≤ ermObj 1 l2Reg loss D f := fun f => by
    dsimp only [ermObj, l2Reg, D]; simp only [inner_zero_right, mul_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    linarith [sq_nonneg ‖f‖]
  have hres := hclaim 1 1 Nat.one_pos Nat.one_pos 1 1 c (Real.exp (-1))
    one_pos one_pos hc_pos.le (Real.exp_pos _) hepsp'_pos
    l2Reg id loss dloss ddloss hasGradientAt_l2Reg stronglyConvex_l2Reg
    hconv hd1 hd2 hlip1 hlip2 D hD 0 hfStar
  dsimp only at hres
  set beta : ℝ := objPerturbEpsPrime 1 1 1 c / 2
  have hbeta_eq : beta = 0.0001 := by dsimp only [beta]; rw [hepsp'_eq]; norm_num
  have hbeta_pos : 0 < beta := by rw [hbeta_eq]; norm_num
  have hbound_eq : 4 * ((1 : ℕ) : ℝ) ^ 2 * (Real.log (((1 : ℕ) : ℝ) / Real.exp (-1))) ^ 2 /
      ((1 : ℝ) * ((1 : ℕ) : ℝ) ^ 2 * (1 : ℝ) ^ 2) = 4 := by
    push_cast; simp [Real.exp_neg, Real.log_exp]
  rw [hbound_eq] at hres
  -- On D = [(0, 1)], objPerturbSol 1 0 l2Reg loss D b = -b, so J(-b) - J(0) = ||b||^2 / 2
  have hsol_eq : ∀ b : EuclideanSpace ℝ (Fin 1), objPerturbSol 1 0 l2Reg loss D b = -b := by
    intro b
    have hbij := objPerturb_bijection Nat.one_pos one_pos le_rfl hasGradientAt_l2Reg
      stronglyConvex_l2Reg hconv hd1 D b
    obtain ⟨f0', ⟨_, hm0⟩, hu0⟩ := hbij
    have hex : ∃! f, ∀ w, objPerturbObj 1 0 l2Reg loss D b f ≤ objPerturbObj 1 0 l2Reg loss D b w :=
      ⟨f0', hm0, fun y hy => by
        have hg0 := grad_eq_zero_of_isMin (objPerturb_hasGradientAt Nat.one_pos 1 0 hasGradientAt_l2Reg hd1 D b y) hy
        have hsub0 := (smul_eq_zero.mp hg0).resolve_left (by norm_num)
        exact hu0 y ⟨(sub_eq_zero.mp hsub0).symm, hy⟩⟩
    have hmap : objPerturbMap 1 0 id dloss D (-b) = b := by
      dsimp only [objPerturbMap, id, D]; simp
    have hmin_nb : ∀ w, objPerturbObj 1 0 l2Reg loss D b (-b) ≤ objPerturbObj 1 0 l2Reg loss D b w := by
      intro w
      dsimp only [objPerturbObj, ermObj, l2Reg, D]
      simp only [Nat.cast_one, one_div, inv_one, one_mul, Fin.sum_univ_one,
        inner_zero_right, mul_zero, zero_div, zero_mul, add_zero]
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖w + b‖ ^ 2 := by positivity
      have hadd := norm_add_sq_real w b
      rw [real_inner_comm] at hadd
      rw [norm_neg, inner_neg_right, real_inner_self_eq_norm_sq]
      linarith
    dsimp only [objPerturbSol]; rw [dif_pos hex]
    exact hex.unique (Classical.choose_spec hex).1 hmin_nb
  -- Compute exact probability P(||b|| <= 2 * sqrt 2) = 1 - exp(-beta * 2 * sqrt 2)
  have hprob_eq : (objPerturbMeasure 1 0 beta l2Reg loss D).real
      {f | ermObj 1 l2Reg loss D f ≤ ermObj 1 l2Reg loss D 0 + 4} =
      1 - Real.exp (-beta * (2 * Real.sqrt 2)) := by
    have hS_meas : MeasurableSet {f : EuclideanSpace ℝ (Fin 1) |
        ermObj 1 l2Reg loss D f ≤ ermObj 1 l2Reg loss D 0 + 4} := by
      have heq : {f : EuclideanSpace ℝ (Fin 1) | ermObj 1 l2Reg loss D f ≤ ermObj 1 l2Reg loss D 0 + 4} =
          {f | ‖f‖ ≤ 2 * Real.sqrt 2} := by
        ext f; dsimp only [ermObj, l2Reg, D]
        simp only [Set.mem_setOf_eq, Nat.cast_one, one_div, inv_one, one_mul, Fin.sum_univ_one,
          inner_zero_right, mul_zero, norm_zero, zero_pow two_ne_zero, add_zero]
        rw [add_le_add_iff_left]
        constructor
        · intro h; nlinarith [norm_nonneg f, Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        · intro h; nlinarith [norm_nonneg f, Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [heq]; exact (isClosed_le continuous_norm continuous_const).measurableSet
    have hpre : objPerturbSol 1 0 l2Reg loss D ⁻¹'
          {f | ermObj 1 l2Reg loss D f ≤ ermObj 1 l2Reg loss D 0 + 4} =
        {b : EuclideanSpace ℝ (Fin 1) | ‖b‖ ≤ 2 * Real.sqrt 2} := by
      ext b; rw [Set.mem_preimage, hsol_eq b]
      dsimp only [ermObj, l2Reg, D]
      simp only [Set.mem_setOf_eq, Nat.cast_one, one_div, inv_one, one_mul, Fin.sum_univ_one,
        inner_zero_right, mul_zero, norm_zero, zero_pow two_ne_zero, add_zero, norm_neg]
      rw [add_le_add_iff_left]
      constructor
      · intro h; nlinarith [norm_nonneg b, Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      · intro h; nlinarith [norm_nonneg b, Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [MeasureTheory.measureReal_def]
    dsimp only [objPerturbMeasure]
    rw [MeasureTheory.Measure.map_apply (objPerturbSol_continuous Nat.one_pos one_pos le_rfl
      hasGradientAt_l2Reg stronglyConvex_l2Reg hconv hd1 D).measurable hS_meas, hpre]
    have hnorm_map := outputPerturbMeasure_norm_eq_gamma Nat.one_pos hbeta_pos
    have hgam_eq : outputPerturbMeasure 1 beta 0 {b | ‖b‖ ≤ 2 * Real.sqrt 2} =
        expMeasure (1 / beta) (Set.Iic (2 * Real.sqrt 2)) := by
      change outputPerturbMeasure 1 beta 0 ((fun b => ‖b‖) ⁻¹' Set.Iic (2 * Real.sqrt 2)) = _
      rw [← MeasureTheory.Measure.map_apply continuous_norm.measurable measurableSet_Iic, hnorm_map]; rfl
    rw [hgam_eq]
    have hIoi := expMeasure_Ioi_eq (one_div_pos.mpr hbeta_pos) (by positivity : 0 ≤ 2 * Real.sqrt 2)
    have harg : -(2 * Real.sqrt 2) / (1 / beta) = -beta * (2 * Real.sqrt 2) := by field_simp [hbeta_pos.ne']
    rw [harg] at hIoi
    have hu : expMeasure (1 / beta) (Set.Iic (2 * Real.sqrt 2)) +
        expMeasure (1 / beta) (Set.Ioi (2 * Real.sqrt 2)) = 1 := by
      rw [← MeasureTheory.measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
        Set.Iic_union_Ioi, expMeasure_univ (one_div_pos.mpr hbeta_pos)]
    rw [hIoi] at hu
    have hsum : ENNReal.ofReal (1 - Real.exp (-beta * (2 * Real.sqrt 2))) +
        ENNReal.ofReal (Real.exp (-beta * (2 * Real.sqrt 2))) = 1 := by
      rw [← ENNReal.ofReal_add (by
          have : Real.exp (-beta * (2 * Real.sqrt 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg 2])
          linarith) (Real.exp_pos _).le, sub_add_cancel, ENNReal.ofReal_one]
    rw [add_comm] at hu
    rw [add_comm (ENNReal.ofReal (1 - Real.exp (-beta * (2 * Real.sqrt 2))))] at hsum
    have hval := (ENNReal.add_right_inj (ENNReal.ofReal_ne_top (r := Real.exp (-beta * (2 * Real.sqrt 2))))).mp
      (hu.trans hsum.symm)
    rw [hval, ENNReal.toReal_ofReal (by
      have : Real.exp (-beta * (2 * Real.sqrt 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg 2])
      linarith)]
  rw [hprob_eq, hbeta_eq] at hres
  -- -0.0001 * 2 * sqrt 2 > -0.001 > -1, so exp(-0.0001 * 2 * sqrt 2) > exp(-1)!
  have hsq2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlt : Real.exp (-1) < Real.exp (-(0.0001 : ℝ) * (2 * Real.sqrt 2)) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

-- Refutation of Theorem 5 (thm:ker:priv) as printed:
-- Algorithm 3 outputs v(i) = sqrt(2/D) [phi(x_i; theta_j)], which for phi(x; psi) = cos(x_0 + psi)
-- (zeta = 1, translation-invariant PD kernel k(x, x') = (1/2) cos(x_0 - x'_0), uniform kbar on [-pi, pi])
-- gives |v(0; psi)| = sqrt(2) * |cos(psi)| > 1.4 for |psi| <= 0.1, exceeding unit norm!
-- With loss(z) = log(1 + exp(10 - z)) (nonnegative, convex, C^inf, |loss'| <= 1, |loss''| <= 1/4),
-- D = [(0, 1)], D' = [(0, -1)], n=1, d=1, Dproj=1, lam=1, eps=1:
-- on S = {(f, psi) | |psi| <= 0.1 and f_0 >= 1.5}, P(S | D) > exp(1.3) * P(S | D') > exp(1) * P(S | D').
lemma cos_phase_kernel_eq (x x' : EuclideanSpace ℝ (Fin 1)) :
    let kbar : ℝ → ℝ := fun ψ => if ψ ∈ Set.Icc (-Real.pi) Real.pi then 1 / (2 * Real.pi) else 0
    let kbarMeas : MeasureTheory.Measure ℝ := MeasureTheory.volume.withDensity (fun ψ => ENNReal.ofReal (kbar ψ))
    (1 / 2 : ℝ) * Real.cos (x 0 - x' 0) = ∫ ψ, Real.cos (x 0 + ψ) * Real.cos (x' 0 + ψ) ∂kbarMeas := by
  intro kbar kbarMeas
  have hpi : 0 < Real.pi := Real.pi_pos
  have hkbar_nn : ∀ ψ, 0 ≤ kbar ψ := fun ψ => by dsimp only [kbar]; split_ifs <;> positivity
  have hkbar_meas : Measurable kbar :=
    Measurable.ite isClosed_Icc.measurableSet measurable_const measurable_const
  have hkb : kbarMeas = MeasureTheory.volume.withDensity (ENNReal.ofReal ∘ kbar) := rfl
  rw [hkb, integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp hkbar_meas)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have heq : ∫ ψ, ((ENNReal.ofReal ∘ kbar) ψ).toReal • (Real.cos (x 0 + ψ) * Real.cos (x' 0 + ψ)) =
      (1 / (2 * Real.pi)) * ∫ ψ in (-Real.pi)..Real.pi,
        (1 / 2) * (Real.cos (x 0 - x' 0) + Real.cos (x 0 + x' 0 + 2 * ψ)) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator isClosed_Icc.measurableSet]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ψ => ?_)
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_ofReal (hkbar_nn ψ), smul_eq_mul]
    dsimp only [kbar]
    by_cases hψ : ψ ∈ Set.Icc (-Real.pi) Real.pi
    · simp only [hψ, ite_true, Set.indicator_of_mem]
      have hcc : Real.cos (x 0 + ψ) * Real.cos (x' 0 + ψ) =
          (1 / 2) * (Real.cos (x 0 - x' 0) + Real.cos (x 0 + x' 0 + 2 * ψ)) := by
        rw [show x 0 - x' 0 = (x 0 + ψ) - (x' 0 + ψ) by ring,
          show x 0 + x' 0 + 2 * ψ = (x 0 + ψ) + (x' 0 + ψ) by ring,
          Real.cos_sub (x 0 + ψ) (x' 0 + ψ),
          Real.cos_add (x 0 + ψ) (x' 0 + ψ)]
        ring
      rw [hcc]
    · simp [hψ, Set.indicator_of_notMem]
  rw [heq, intervalIntegral.integral_const_mul]
  have hcos_zero : ∫ ψ in (-Real.pi)..Real.pi, Real.cos (x 0 + x' 0 + 2 * ψ) = 0 := by
    have h1 := intervalIntegral.integral_comp_mul_add (fun t => Real.cos t) (a := -Real.pi) (b := Real.pi)
      (by norm_num : (2 : ℝ) ≠ 0) (x 0 + x' 0)
    rw [show (fun ψ => Real.cos (2 * ψ + (x 0 + x' 0))) = (fun ψ => Real.cos (x 0 + x' 0 + 2 * ψ)) by
      ext ψ; congr 1; ring] at h1
    rw [h1, integral_cos]
    have hsin : Real.sin (2 * Real.pi + (x 0 + x' 0)) = Real.sin (2 * -Real.pi + (x 0 + x' 0)) := by
      have heq : 2 * Real.pi + (x 0 + x' 0) =
          (2 * -Real.pi + (x 0 + x' 0)) + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [heq, Real.sin_add_nat_mul_two_pi]
    rw [hsin, sub_self, smul_zero]
  have hc_int : IntervalIntegrable (fun ψ => Real.cos (x 0 + x' 0 + 2 * ψ)) MeasureTheory.volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp (continuous_const.add (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hc_int,
    intervalIntegral.integral_const, hcos_zero, add_zero, smul_eq_mul]
  field_simp [hpi.ne']; ring

lemma cos_phase_kernel_pd (m : ℕ) (xs : Fin m → EuclideanSpace ℝ (Fin 1)) (cs : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, cs i * cs j * ((1 / 2 : ℝ) * Real.cos (xs i 0 - xs j 0)) := by
  have heq : ∑ i : Fin m, ∑ j : Fin m, cs i * cs j * ((1 / 2 : ℝ) * Real.cos (xs i 0 - xs j 0)) =
      (1 / 2) * ((∑ i : Fin m, cs i * Real.cos (xs i 0)) ^ 2 +
        (∑ i : Fin m, cs i * Real.sin (xs i 0)) ^ 2) := by
    rw [sq, sq, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.cos_sub]; ring
  rw [heq]; positivity

lemma shifted_lrLoss_hd1 (z : ℝ) :
    HasDerivAt (fun t : ℝ => lrLoss (t - 10)) (-1 / (1 + Real.exp (z - 10))) z := by
  have h1 : HasDerivAt (fun t : ℝ => -(t - 10)) (-1) z :=
    ((hasDerivAt_id z).sub_const 10).neg
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t - 10))) (Real.exp (-(z - 10)) * (-1)) z :=
    h1.exp
  have h3 : HasDerivAt (fun t : ℝ => 1 + Real.exp (-(t - 10))) (Real.exp (-(z - 10)) * (-1)) z :=
    h2.const_add 1
  have h4 := h3.log (by positivity)
  refine h4.congr_deriv ?_
  have hpos : 0 < Real.exp (z - 10) := Real.exp_pos (z - 10)
  rw [Real.exp_neg]; field_simp [hpos.ne']; ring

lemma shifted_lrLoss_hd2 (z : ℝ) :
    HasDerivAt (fun t : ℝ => -1 / (1 + Real.exp (t - 10)))
      (Real.exp (z - 10) / (1 + Real.exp (z - 10)) ^ 2) z := by
  have h1 : HasDerivAt (fun t : ℝ => t - 10) 1 z := (hasDerivAt_id z).sub_const 10
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (t - 10)) (Real.exp (z - 10) * 1) z := h1.exp
  have h3 : HasDerivAt (fun t : ℝ => 1 + Real.exp (t - 10)) (Real.exp (z - 10) * 1) z :=
    h2.const_add 1
  exact ((hasDerivAt_const z (-1 : ℝ)).div h3 (by positivity)).congr_deriv (by ring)

lemma shifted_lrLoss_props :
    ConvexOn ℝ Set.univ (fun z : ℝ => lrLoss (z - 10)) ∧
    (∀ z : ℝ, HasDerivAt (fun t : ℝ => lrLoss (t - 10)) (-1 / (1 + Real.exp (z - 10))) z) ∧
    (∀ z : ℝ, HasDerivAt (fun t : ℝ => -1 / (1 + Real.exp (t - 10))) (Real.exp (z - 10) / (1 + Real.exp (z - 10)) ^ 2) z) ∧
    (∀ z : ℝ, |-1 / (1 + Real.exp (z - 10))| ≤ 1) ∧
    (∀ z : ℝ, |Real.exp (z - 10) / (1 + Real.exp (z - 10)) ^ 2| ≤ 1 / 4) ∧
    (∀ z : ℝ, 0 ≤ lrLoss (z - 10)) := by
  obtain ⟨hlr_conv, _, _, hlr_l1, hlr_l2, hlr_nn⟩ := lrLoss_props
  have hconv : ConvexOn ℝ Set.univ (fun z : ℝ => lrLoss (z - 10)) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab => by
      have h := hlr_conv.2 (Set.mem_univ (x - 10)) (Set.mem_univ (y - 10)) ha hb hab
      simp only [smul_eq_mul] at h ⊢
      have he : a * x + b * y - 10 = a * (x - 10) + b * (y - 10) := by linarith
      rwa [he]⟩
  exact ⟨hconv, shifted_lrLoss_hd1, shifted_lrLoss_hd2,
    fun z => hlr_l1 (z - 10), fun z => hlr_l2 (z - 10), fun z => hlr_nn (z - 10)⟩

lemma cos_phase_erm_abs_le (θ : Fin 1 → ℝ) (hθ : |θ 0| ≤ 0.1) (y : ℝ) (hy : y = 1 ∨ y = -1) :
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x ψ => Real.cos (x 0 + ψ)
    let loss : ℝ → ℝ := fun z => lrLoss (z - 10)
    let D : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ := fun _ => (0, y)
    |(ermSol 1 l2Reg loss (alg3Dataset φ θ D)) 0| ≤ 1.5 := by
  intro φ loss D
  obtain ⟨hconv, hd1, _, _, _, _⟩ := shifted_lrLoss_props
  set fStar := ermSol 1 l2Reg loss (alg3Dataset φ θ D)
  have hmin : ∀ w, ermObj 1 l2Reg loss (alg3Dataset φ θ D) fStar ≤
      ermObj 1 l2Reg loss (alg3Dataset φ θ D) w := by
    have hex := stronglyConvex_existsUnique_min one_pos
      (fun g => ermObj_hasGradientAt 1 hasGradientAt_l2Reg hd1 (alg3Dataset φ θ D) g)
      (ermObj_stronglyConvex one_pos stronglyConvex_l2Reg hconv (alg3Dataset φ θ D))
    dsimp only [fStar, ermSol]; rw [dif_pos hex]; exact (Classical.choose_spec hex).1
  have hg0 := grad_eq_zero_of_isMin
    (ermObj_hasGradientAt 1 hasGradientAt_l2Reg hd1 (alg3Dataset φ θ D) fStar) hmin
  have hc0 := congrFun (congrArg WithLp.ofLp hg0) 0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Nat.cast_one, one_div, inv_one,
    one_mul, Fin.sum_univ_one, PiLp.zero_apply, alg3Dataset, D] at hc0
  have hv_eq : (alg3Feature φ θ 0) 0 = Real.sqrt 2 * Real.cos (θ 0) := by
    simp [alg3Feature, φ]
  have hin : inner ℝ fStar (alg3Feature φ θ 0) = fStar 0 * (alg3Feature φ θ 0) 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]; simp [mul_comm]
  rw [hin] at hc0
  have hs : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_iff]; norm_num
  have hsq_t : (θ 0) ^ 2 ≤ 0.01 := by nlinarith only [abs_nonneg (θ 0), sq_abs (θ 0), hθ]
  have hcos_nn : 0 ≤ Real.cos (θ 0) := by linarith only [Real.one_sub_sq_div_two_le_cos (x := θ 0), hsq_t]
  have hv_nn : 0 ≤ (alg3Feature φ θ 0) 0 := by rw [hv_eq]; exact mul_nonneg (Real.sqrt_nonneg 2) hcos_nn
  have hv_le : (alg3Feature φ θ 0) 0 ≤ 1.5 := by
    rw [hv_eq]; nlinarith only [Real.cos_le_one (θ 0), hs, Real.sqrt_nonneg 2, hcos_nn]
  have heq_neg : y * (-1 / (1 + Real.exp (y * (fStar 0 * (alg3Feature φ θ 0) 0) - 10))) * (alg3Feature φ θ 0) 0 =
      -(y * (alg3Feature φ θ 0) 0 * (1 / (1 + Real.exp (y * (fStar 0 * (alg3Feature φ θ 0) 0) - 10)))) := by ring
  have hf_eq : fStar 0 = y * (alg3Feature φ θ 0) 0 * (1 / (1 + Real.exp (y * (fStar 0 * (alg3Feature φ θ 0) 0) - 10))) := by
    linarith only [hc0, heq_neg]
  have hfrac_nn : 0 ≤ 1 / (1 + Real.exp (y * (fStar 0 * (alg3Feature φ θ 0) 0) - 10)) := by positivity
  have hfrac_le : 1 / (1 + Real.exp (y * (fStar 0 * (alg3Feature φ θ 0) 0) - 10)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Real.exp_pos (y * (fStar 0 * (alg3Feature φ θ 0) 0) - 10)])
  rw [hf_eq, abs_mul, abs_mul, abs_of_nonneg hv_nn, abs_of_nonneg hfrac_nn]
  have hy1 : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
  rw [hy1, one_mul]
  exact (mul_le_mul_of_nonneg_left hfrac_le hv_nn).trans (by linarith only [hv_le])

theorem aux_refute_claim_16 : ¬ aux_claim_16 := by
  intro hclaim
  let kbar (ψ : ℝ) : ℝ := if ψ ∈ Set.Icc (-Real.pi) Real.pi then 1 / (2 * Real.pi) else 0
  let kbarMeas : MeasureTheory.Measure ℝ :=
    MeasureTheory.volume.withDensity (fun ψ => ENNReal.ofReal (kbar ψ))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hkbar_nn : ∀ ψ, 0 ≤ kbar ψ := fun ψ => by dsimp only [kbar]; split_ifs <;> positivity
  have hkbar_meas : Measurable kbar :=
    Measurable.ite isClosed_Icc.measurableSet measurable_const measurable_const
  haveI : MeasureTheory.IsProbabilityMeasure kbarMeas := by
    refine ⟨?_⟩
    dsimp only [kbarMeas]
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ]
    have hcongr : ∫⁻ ψ, ENNReal.ofReal (kbar ψ) =
        ∫⁻ _ψ in Set.Icc (-Real.pi) Real.pi, ENNReal.ofReal (1 / (2 * Real.pi)) := by
      rw [← MeasureTheory.lintegral_indicator isClosed_Icc.measurableSet]
      refine MeasureTheory.lintegral_congr fun ψ => ?_
      dsimp only [kbar]; by_cases h : ψ ∈ Set.Icc (-Real.pi) Real.pi <;> simp [Set.indicator, h]
    rw [hcongr, MeasureTheory.setLIntegral_const, Real.volume_Icc,
      show Real.pi - -Real.pi = 2 * Real.pi by ring, ← ENNReal.ofReal_mul (by positivity)]
    have : 1 / (2 * Real.pi) * (2 * Real.pi) = 1 := by field_simp [hpi.ne']
    rw [this, ENNReal.ofReal_one]
  let k (x x' : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2) * Real.cos (x 0 - x' 0)
  let φ (x : EuclideanSpace ℝ (Fin 1)) (ψ : ℝ) : ℝ := Real.cos (x 0 + ψ)
  have hk_int : ∀ x x', k x x' = ∫ ψ, φ x ψ * φ x' ψ ∂kbarMeas :=
    fun x x' => cos_phase_kernel_eq x x'
  have hk_pd : ∀ (m : ℕ) (xs : Fin m → EuclideanSpace ℝ (Fin 1)) (cs : Fin m → ℝ),
      0 ≤ ∑ i : Fin m, ∑ j : Fin m, cs i * cs j * k (xs i) (xs j) :=
    fun m xs cs => cos_phase_kernel_pd m xs cs
  -- Shifted logistic loss: loss(z) = log(1 + exp(10 - z))
  let loss (z : ℝ) : ℝ := lrLoss (z - 10)
  let dloss (z : ℝ) : ℝ := -1 / (1 + Real.exp (z - 10))
  let ddloss (z : ℝ) : ℝ := Real.exp (z - 10) / (1 + Real.exp (z - 10)) ^ 2
  obtain ⟨hconv, hd1, hd2, hlr_l1, hlr_l2, hlr_nn⟩ := shifted_lrLoss_props
  let D : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ := fun _ => (0, 1)
  let D' : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ := fun _ => (0, -1)
  have hdp := hclaim 1 1 1 Nat.one_pos Nat.one_pos Nat.one_pos 1 1 1
    one_pos one_pos one_pos ℝ kbarMeas kbar k φ
    ⟨1 / (2 * Real.pi), fun ψ => ⟨hkbar_nn ψ, by dsimp only [kbar]; split_ifs; exact le_rfl; positivity⟩⟩
    (fun x x' h => by dsimp only [k]; congr 2; simp)
    hk_pd hk_int
    (fun x ψ _ => Real.abs_cos_le_one _)
    (fun x => Real.continuous_cos.measurable.comp (measurable_const.add measurable_id))
    loss dloss ddloss hlr_nn hconv hd1 hd2
    hlr_l1 hlr_l2
    D D' (fun _ => by simp [D]) (fun _ => by simp [D'])
    ⟨0, fun i hi => (hi (Subsingleton.elim i 0)).elim⟩
  -- Test on measurable event S = {(f, θ) | |θ 0| ≤ 0.1 ∧ f 0 ≥ 1.5}
  let S : Set (EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ)) :=
    {p | |p.2 0| ≤ 0.1 ∧ 1.5 ≤ p.1 0}
  have hS_meas : MeasurableSet S :=
    ((isClosed_le (continuous_abs.comp ((continuous_apply 0).comp continuous_snd)) continuous_const).inter
      (isClosed_le continuous_const ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst))).measurableSet
  have hup := (hdp S hS_meas).2
  -- Evaluate both sides via bind_apply
  let piK := MeasureTheory.Measure.pi (fun _ : Fin 1 => kbarMeas)
  haveI : MeasureTheory.IsProbabilityMeasure piK := inferInstance
  have hbeta_eq : ((1 : ℕ) : ℝ) * (1 : ℝ) * (1 : ℝ) / 2 = (1 / 2 : ℝ) := by norm_num
  have hbind_eq : ∀ (E : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ),
      alg3Alg1JointMeasure 1 1 l2Reg loss φ kbarMeas E S =
        ∫⁻ θ, outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ E))
          {f | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} ∂piK := by
    intro E
    have hm_sol : Measurable (fun θ : Fin 1 → ℝ => ermSol 1 l2Reg loss (alg3Dataset φ θ E)) := by
      have hm_ds : Measurable (fun θ : Fin 1 → ℝ => alg3Dataset φ θ E) := by
        refine measurable_pi_iff.mpr fun i => ?_
        refine Measurable.prodMk ?_ measurable_const
        dsimp only [alg3Feature]
        have hvec_eq : (fun θ : Fin 1 → ℝ =>
            Real.sqrt (2 / ((1 : ℕ) : ℝ)) • WithLp.toLp 2 (fun j : Fin 1 => φ (E i).1 (θ j))) =
          fun θ => Real.sqrt (2 / ((1 : ℕ) : ℝ)) •
            (Real.cos ((E i).1 0 + θ 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
          ext θ j; fin_cases j; simp [φ]
        rw [hvec_eq]
        have hc1 : Continuous (fun θ : Fin 1 → ℝ => Real.cos ((E i).1 0 + θ 0)) :=
          Real.continuous_cos.comp (continuous_const.add (continuous_apply (0 : Fin 1)))
        have hc : Continuous (fun θ : Fin 1 → ℝ =>
            Real.sqrt (2 / ((1 : ℕ) : ℝ)) •
              (Real.cos ((E i).1 0 + θ 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :=
          (hc1.smul continuous_const).const_smul (Real.sqrt (2 / ((1 : ℕ) : ℝ)))
        exact hc.measurable
      exact (ermSol_continuous_l2 Nat.one_pos one_pos hconv hd1
        (continuous_iff_continuousAt.mpr fun z => (hd2 z).continuousAt)).measurable.comp hm_ds
    have hm_kern : Measurable (fun θ : Fin 1 → ℝ =>
        (outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ E))).map
          (fun f => (f, θ))) := by
      refine MeasureTheory.Measure.measurable_of_measurable_coe _ fun T hT => ?_
      have hrew : (fun θ : Fin 1 → ℝ =>
          ((outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ E))).map
            (fun f => (f, θ))) T) =
        fun θ => ∫⁻ f, ENNReal.ofReal (outputPerturbDensity 1 (1 / 2)
          (f - ermSol 1 l2Reg loss (alg3Dataset φ θ E))) *
          T.indicator (fun _ => (1 : ENNReal)) (f, θ) ∂MeasureTheory.volume := by
        ext θ
        have hmpair : Measurable (fun f : EuclideanSpace ℝ (Fin 1) => (f, θ)) :=
          measurable_id.prodMk measurable_const
        rw [MeasureTheory.Measure.map_apply hmpair hT]
        dsimp only [outputPerturbMeasure]
        rw [MeasureTheory.withDensity_apply _ (hmpair hT),
          ← MeasureTheory.lintegral_indicator (hmpair hT)]
        refine MeasureTheory.lintegral_congr fun f => ?_
        by_cases hf : (f, θ) ∈ T <;> simp [Set.indicator, hf]
      rw [hrew]
      have hm_joint : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ) =>
          ENNReal.ofReal (outputPerturbDensity 1 (1 / 2)
            (p.1 - ermSol 1 l2Reg loss (alg3Dataset φ p.2 E))) *
            T.indicator (fun _ => (1 : ENNReal)) p) :=
        (ENNReal.measurable_ofReal.comp (by
          dsimp only [outputPerturbDensity]
          exact measurable_const.mul (Real.continuous_exp.measurable.comp
            (measurable_const.mul (continuous_norm.measurable.comp
              (measurable_fst.sub (hm_sol.comp measurable_snd))))))).mul
          (measurable_const.indicator hT)
      exact hm_joint.lintegral_prod_left'
    dsimp only [alg3Alg1JointMeasure]
    rw [hbeta_eq, MeasureTheory.Measure.bind_apply hS_meas hm_kern.aemeasurable]
    refine MeasureTheory.lintegral_congr fun θ => ?_
    have hmpair : Measurable (fun f : EuclideanSpace ℝ (Fin 1) => (f, θ)) :=
      measurable_id.prodMk measurable_const
    rw [MeasureTheory.Measure.map_apply hmpair hS_meas]
    rfl
  rw [hbind_eq D, hbind_eq D'] at hup
  -- For |θ 0| ≤ 0.1: v = sqrt(2) * cos(θ 0) >= 1.4, so f1 >= 1.3 and f2 <= -1.3!
  have hsol_est : ∀ θ : Fin 1 → ℝ, |θ 0| ≤ 0.1 →
      1.3 ≤ (ermSol 1 l2Reg loss (alg3Dataset φ θ D)) 0 ∧
      (ermSol 1 l2Reg loss (alg3Dataset φ θ D')) 0 ≤ -1.3 := by
    intro θ hθ
    have hcos_ge : 0.99 ≤ Real.cos (θ 0) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := θ 0)
      have hsq : (θ 0) ^ 2 ≤ 0.01 := by nlinarith [abs_nonneg (θ 0), sq_abs (θ 0)]
      linarith
    have hsq2 : (1.41 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hv_eq : (alg3Dataset φ θ D 0).1 0 = Real.sqrt 2 * Real.cos (θ 0) := by
      simp [alg3Dataset, alg3Feature, φ, D]
    have hv_ge : 1.39 ≤ (alg3Dataset φ θ D 0).1 0 := by rw [hv_eq]; nlinarith
    have hv_le : (alg3Dataset φ θ D 0).1 0 ≤ 1.5 := by
      rw [hv_eq]
      have hs : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_iff]; norm_num
      nlinarith [Real.cos_le_one (θ 0), hcos_ge]
    set v := (alg3Dataset φ θ D 0).1 0
    have hstat : ∀ (y : ℝ) (fStar : EuclideanSpace ℝ (Fin 1)),
        (∀ w, ermObj 1 l2Reg loss (fun _ : Fin 1 => ((alg3Dataset φ θ D 0).1, y)) fStar ≤
          ermObj 1 l2Reg loss (fun _ : Fin 1 => ((alg3Dataset φ θ D 0).1, y)) w) →
        fStar 0 = y * v / (1 + Real.exp (y * v * fStar 0 - 10)) := by
      intro y fStar hm
      have hg0 := grad_eq_zero_of_isMin
        (ermObj_hasGradientAt 1 hasGradientAt_l2Reg hd1 (fun _ : Fin 1 => ((alg3Dataset φ θ D 0).1, y)) fStar) hm
      have hc0 := congrFun (congrArg WithLp.ofLp hg0) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Nat.cast_one, one_div, inv_one,
        one_mul, Fin.sum_univ_one, PiLp.zero_apply, dloss] at hc0
      have hin : inner ℝ fStar (alg3Dataset φ θ D 0).1 = fStar 0 * v := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, v, mul_comm]
      rw [hin] at hc0
      have he : 0 < 1 + Real.exp (y * v * fStar 0 - 10) := by positivity
      have harg : y * (fStar 0 * v) - 10 = y * v * fStar 0 - 10 := by ring
      rw [harg] at hc0
      linarith [show y * (-1 / (1 + Real.exp (y * v * fStar 0 - 10))) * v =
        -(y * v / (1 + Real.exp (y * v * fStar 0 - 10))) by ring]
    have hmin1 : ∀ w, ermObj 1 l2Reg loss (alg3Dataset φ θ D) (ermSol 1 l2Reg loss (alg3Dataset φ θ D)) ≤
        ermObj 1 l2Reg loss (alg3Dataset φ θ D) w := by
      have hex := stronglyConvex_existsUnique_min one_pos
        (fun f => ermObj_hasGradientAt 1 hasGradientAt_l2Reg hd1 (alg3Dataset φ θ D) f)
        (ermObj_stronglyConvex one_pos stronglyConvex_l2Reg hconv (alg3Dataset φ θ D))
      dsimp only [ermSol]; rw [dif_pos hex]; exact (Classical.choose_spec hex).1
    have hmin2 : ∀ w, ermObj 1 l2Reg loss (alg3Dataset φ θ D') (ermSol 1 l2Reg loss (alg3Dataset φ θ D')) ≤
        ermObj 1 l2Reg loss (alg3Dataset φ θ D') w := by
      have hex := stronglyConvex_existsUnique_min one_pos
        (fun f => ermObj_hasGradientAt 1 hasGradientAt_l2Reg hd1 (alg3Dataset φ θ D') f)
        (ermObj_stronglyConvex one_pos stronglyConvex_l2Reg hconv (alg3Dataset φ θ D'))
      dsimp only [ermSol]; rw [dif_pos hex]; exact (Classical.choose_spec hex).1
    have hD_eq : alg3Dataset φ θ D = fun _ : Fin 1 => ((alg3Dataset φ θ D 0).1, (1 : ℝ)) := by
      funext i; fin_cases i; rfl
    have hD'_eq : alg3Dataset φ θ D' = fun _ : Fin 1 => ((alg3Dataset φ θ D 0).1, (-1 : ℝ)) := by
      funext i; fin_cases i; simp [alg3Dataset, D, D']
    have hs1 := hstat 1 _ (hD_eq ▸ hmin1)
    have hs2 := hstat (-1) _ (hD'_eq ▸ hmin2)
    rw [← hD_eq] at hs1
    rw [← hD'_eq] at hs2
    have hf1_le : (ermSol 1 l2Reg loss (alg3Dataset φ θ D)) 0 ≤ v := by
      rw [hs1, one_mul, div_le_iff₀ (by positivity)]
      nlinarith [Real.exp_pos (v * (ermSol 1 l2Reg loss (alg3Dataset φ θ D)) 0 - 10)]
    have hf2_ge : -v ≤ (ermSol 1 l2Reg loss (alg3Dataset φ θ D')) 0 := by
      rw [hs2, neg_one_mul, le_div_iff₀ (by positivity)]
      nlinarith [Real.exp_pos (-v * (ermSol 1 l2Reg loss (alg3Dataset φ θ D')) 0 - 10)]
    have hexp_small : Real.exp (-7) < 0.01 := by
      have h1 : Real.exp 7 > 100 := by
        have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h7 : (2 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at h7; norm_num at h7; linarith
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    refine ⟨?_, ?_⟩
    · rw [hs1, one_mul]
      have he_le : Real.exp (v * (ermSol 1 l2Reg loss (alg3Dataset φ θ D)) 0 - 10) ≤ 0.01 := by
        refine (Real.exp_le_exp.mpr ?_).trans hexp_small.le
        nlinarith
      rw [le_div_iff₀ (by positivity)]; nlinarith
    · rw [hs2, neg_one_mul]
      have he_le : Real.exp (-v * (ermSol 1 l2Reg loss (alg3Dataset φ θ D')) 0 - 10) ≤ 0.01 := by
        refine (Real.exp_le_exp.mpr ?_).trans hexp_small.le
        nlinarith
      rw [div_le_iff₀ (by positivity)]; nlinarith
  -- For every |θ 0| ≤ 0.1, P_f1(f_0 ≥ 1.5) ≥ exp(1.3) * P_f2(f_0 ≥ 1.5)!
  have hpointwise : ∀ θ : Fin 1 → ℝ,
      ENNReal.ofReal (Real.exp 1.3) *
        outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ D'))
          {f | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} ≤
      outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ D))
        {f | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} := by
    intro θ
    by_cases hθ : |θ 0| ≤ 0.1
    · obtain ⟨hf1, hf2⟩ := hsol_est θ hθ
      set f1 := ermSol 1 l2Reg loss (alg3Dataset φ θ D)
      set f2 := ermSol 1 l2Reg loss (alg3Dataset φ θ D')
      have hset : {f : EuclideanSpace ℝ (Fin 1) | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} = {f | 1.5 ≤ f 0} := by
        ext f; simp [hθ]
      rw [hset]
      have hS0 : MeasurableSet {f : EuclideanSpace ℝ (Fin 1) | 1.5 ≤ f 0} :=
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).measurableSet
      dsimp only [outputPerturbMeasure]
      rw [MeasureTheory.withDensity_apply _ hS0, MeasureTheory.withDensity_apply _ hS0,
        ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine MeasureTheory.setLIntegral_mono_ae' hS0 (Filter.Eventually.of_forall fun f hf => ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [outputPerturbDensity]
      have hnorm1 : ‖f - f1‖ = f 0 - f1 0 := by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_one]
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]
        change 0 ≤ f 0 - f1 0
        -- wait: f1 0 could be <= 1.5, check! f1 0 <= v <= 1.5!
        have hab := cos_phase_erm_abs_le θ hθ 1 (Or.inl rfl)
        linarith [(abs_le.mp hab).2, Set.mem_setOf.mp hf]
      have hnorm2 : ‖f - f2‖ = f 0 - f2 0 := by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_one]
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith [Set.mem_setOf.mp hf])]
      rw [hnorm1, hnorm2]
      have halpha_pos := outputPerturbAlpha_pos 1 (by norm_num : (0 : ℝ) < 1 / 2)
      rw [show Real.exp 1.3 * (1 / outputPerturbAlpha 1 (1 / 2) * Real.exp (-(1 / 2) * (f 0 - f2 0))) =
          1 / outputPerturbAlpha 1 (1 / 2) * Real.exp (1.3 + -(1 / 2) * (f 0 - f2 0)) by
        rw [Real.exp_add]; ring]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (one_div_nonneg.mpr halpha_pos.le)
    · have hemp : {f : EuclideanSpace ℝ (Fin 1) | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} = ∅ := by
        ext f; simp [hθ]
      simp [hemp]
  have hlow_int : ENNReal.ofReal (Real.exp 1.3) *
        ∫⁻ θ, outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ D'))
          {f | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} ∂piK ≤
      ∫⁻ θ, outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ D))
        {f | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} ∂piK := by
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact MeasureTheory.lintegral_mono hpointwise
  -- Show RHS integral I2 is strictly positive and finite (<= 1)
  set I2 := ∫⁻ θ, outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ D'))
    {f | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} ∂piK
  have hI2_lt_top : I2 ≠ ⊤ := by
    have hle1 : I2 ≤ 1 := by
      calc I2 ≤ ∫⁻ _θ, (1 : ENNReal) ∂piK := MeasureTheory.lintegral_mono fun θ => by
              calc outputPerturbMeasure 1 (1 / 2) _ _ ≤ outputPerturbMeasure 1 (1 / 2) _ Set.univ :=
                    MeasureTheory.measure_mono (Set.subset_univ _)
                _ = 1 := outputPerturbMeasure_univ 1 (by norm_num) _
        _ = 1 := by simp [MeasureTheory.lintegral_const, MeasureTheory.measure_univ]
    exact (lt_of_le_of_lt hle1 ENNReal.one_lt_top).ne
  have hI2_pos : 0 < I2 := by
    have hbox_pos : 0 < piK {θ : Fin 1 → ℝ | |θ 0| ≤ 0.1} := by
      have hpre : {θ : Fin 1 → ℝ | |θ 0| ≤ 0.1} = Set.univ.pi (fun _ : Fin 1 => Set.Icc (-0.1 : ℝ) 0.1) := by
        ext θ; simp only [Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc, Fin.forall_fin_one, abs_le]
      rw [hpre, MeasureTheory.Measure.pi_pi, Fin.prod_univ_one]
      dsimp only [kbarMeas]
      rw [MeasureTheory.withDensity_apply _ isClosed_Icc.measurableSet]
      have hsub : Set.Icc (-0.1 : ℝ) 0.1 ⊆ Set.Icc (-Real.pi) Real.pi := by
        intro x ⟨a, b⟩; exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      have hcongr : ∫⁻ ψ in Set.Icc (-0.1 : ℝ) 0.1, ENNReal.ofReal (kbar ψ) =
          ∫⁻ _ψ in Set.Icc (-0.1 : ℝ) 0.1, ENNReal.ofReal (1 / (2 * Real.pi)) :=
        MeasureTheory.setLIntegral_congr_fun isClosed_Icc.measurableSet fun ψ hψ => by
          dsimp only [kbar]; rw [if_pos (hsub hψ)]
      rw [hcongr, MeasureTheory.setLIntegral_const, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have hfloor : ∃ c0 : ENNReal, 0 < c0 ∧ ∀ θ : Fin 1 → ℝ, |θ 0| ≤ 0.1 →
        c0 ≤ outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ D'))
          {f | 1.5 ≤ f 0} := by
      let c0 : ENNReal := outputPerturbMeasure 1 (1 / 2) (WithLp.toLp 2 (fun _ : Fin 1 => (-1.5 : ℝ)))
        {f | 1.5 ≤ f 0}
      refine ⟨c0, ?_, fun θ hθ => ?_⟩
      · have hS0 : MeasurableSet {f : EuclideanSpace ℝ (Fin 1) | 1.5 ≤ f 0} :=
          (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).measurableSet
        dsimp only [c0, outputPerturbMeasure]
        rw [MeasureTheory.withDensity_apply _ hS0]
        have hsub : Metric.ball (WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ))) 0.5 ⊆
            {f : EuclideanSpace ℝ (Fin 1) | 1.5 ≤ f 0} := by
          intro f hf
          rw [Metric.mem_ball, dist_eq_norm] at hf
          have hcoord : |f.ofLp 0 - 2| ≤ ‖f - WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ))‖ := by
            rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
          change 1.5 ≤ f.ofLp 0
          linarith only [(abs_le.mp (hcoord.trans hf.le)).1]
        have halpha_pos := outputPerturbAlpha_pos 1 (by norm_num : (0 : ℝ) < 1 / 2)
        have hlow : ENNReal.ofReal (1 / outputPerturbAlpha 1 (1 / 2) * Real.exp (-2)) *
              MeasureTheory.volume (Metric.ball (WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ))) 0.5) ≤
            ∫⁻ f in {f | 1.5 ≤ f 0}, ENNReal.ofReal (outputPerturbDensity 1 (1 / 2)
              (f - WithLp.toLp 2 (fun _ : Fin 1 => (-1.5 : ℝ)))) := by
          calc _ = ∫⁻ _f in Metric.ball (WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ))) 0.5,
                  ENNReal.ofReal (1 / outputPerturbAlpha 1 (1 / 2) * Real.exp (-2)) := by
                  rw [MeasureTheory.setLIntegral_const]
            _ ≤ ∫⁻ f in Metric.ball (WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ))) 0.5,
                  ENNReal.ofReal (outputPerturbDensity 1 (1 / 2)
                    (f - WithLp.toLp 2 (fun _ : Fin 1 => (-1.5 : ℝ)))) := by
                  refine MeasureTheory.setLIntegral_mono_ae' measurableSet_ball
                    (Filter.Eventually.of_forall fun f hf => ?_)
                  apply ENNReal.ofReal_le_ofReal; dsimp only [outputPerturbDensity]
                  apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr halpha_pos.le)
                  apply Real.exp_le_exp.mpr
                  rw [Metric.mem_ball, dist_eq_norm] at hf
                  have hcoord : |f 0 - 2| ≤ 0.5 := by
                    have h1 : |f 0 - 2| ≤ ‖f - WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ))‖ := by
                      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
                    linarith
                  have hn : ‖f - WithLp.toLp 2 (fun _ : Fin 1 => (-1.5 : ℝ))‖ ≤ 4 := by
                    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_one]
                    rw [Real.sqrt_sq_eq_abs, abs_le]; constructor <;> linarith [(abs_le.mp hcoord).1, (abs_le.mp hcoord).2]
                  linarith
            _ ≤ _ := MeasureTheory.lintegral_mono_set hsub
        exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          (Metric.measure_ball_pos _ _ (by norm_num)).ne') hlow
      · have hS0 : MeasurableSet {f : EuclideanSpace ℝ (Fin 1) | 1.5 ≤ f 0} :=
          (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).measurableSet
        set f2 := ermSol 1 l2Reg loss (alg3Dataset φ θ D')
        have hf2_ge : -1.5 ≤ f2 0 :=
          (abs_le.mp (cos_phase_erm_abs_le θ hθ (-1) (Or.inr rfl))).1
        dsimp only [c0, outputPerturbMeasure]
        rw [MeasureTheory.withDensity_apply _ hS0, MeasureTheory.withDensity_apply _ hS0]
        refine MeasureTheory.setLIntegral_mono_ae' hS0 (Filter.Eventually.of_forall fun f hf => ?_)
        apply ENNReal.ofReal_le_ofReal; dsimp only [outputPerturbDensity]
        apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (outputPerturbAlpha_pos 1 (by norm_num)).le)
        apply Real.exp_le_exp.mpr
        have h1 : ‖f - f2‖ = f 0 - f2 0 := by
          rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_one]
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith [Set.mem_setOf.mp hf, (hsol_est θ hθ).2])]
        have h2 : ‖f - WithLp.toLp 2 (fun _ : Fin 1 => (-1.5 : ℝ))‖ = f 0 + 1.5 := by
          rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_one]
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith [Set.mem_setOf.mp hf])]
        rw [h1, h2]; linarith
    obtain ⟨c0, hc0_pos, hc0_le⟩ := hfloor
    have hlow : c0 * piK {θ : Fin 1 → ℝ | |θ 0| ≤ 0.1} ≤ I2 := by
      calc c0 * piK {θ : Fin 1 → ℝ | |θ 0| ≤ 0.1}
          = ∫⁻ _θ in {θ : Fin 1 → ℝ | |θ 0| ≤ 0.1}, c0 ∂piK := (MeasureTheory.setLIntegral_const _ _).symm
        _ ≤ ∫⁻ θ in {θ : Fin 1 → ℝ | |θ 0| ≤ 0.1},
              outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ D'))
                {f | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} ∂piK := by
            refine MeasureTheory.setLIntegral_mono_ae'
              (isClosed_le (continuous_abs.comp (continuous_apply 0)) continuous_const).measurableSet
              (Filter.Eventually.of_forall fun θ hθ => ?_)
            have hset : {f : EuclideanSpace ℝ (Fin 1) | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} = {f | 1.5 ≤ f 0} := by
              ext f; exact ⟨fun h => h.2, fun h => ⟨hθ, h⟩⟩
            rw [hset]; exact hc0_le θ hθ
        _ ≤ I2 := MeasureTheory.setLIntegral_le_lintegral _ _
    exact lt_of_lt_of_le (ENNReal.mul_pos hc0_pos.ne' hbox_pos.ne') hlow
  have hcontra : ENNReal.ofReal (Real.exp 1.3) * I2 ≤ ENNReal.ofReal (Real.exp 1) * I2 :=
    hlow_int.trans hup
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI2_lt_top) hcontra
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
  have hI2_rpos : 0 < I2.toReal := ENNReal.toReal_pos hI2_pos.ne' hI2_lt_top
  have hexp_le : Real.exp 1.3 ≤ Real.exp 1 := le_of_mul_le_mul_right hr hI2_rpos
  have : (1.3 : ℝ) ≤ 1 := Real.exp_le_exp.mp hexp_le
  norm_num at this

-- === MODULE: M13_FixStmts.lean ===
-- ============================================================================
-- Dispute Rescue definitions and statements for arXiv:0912.0071 (11 claims)
-- ============================================================================

-- Strict binary-label dataset: ||x_i|| <= 1 and y_i in {-1, +1} (Section 2.1)
def binaryValidDataset {n d : ℕ} (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : Prop :=
  ∀ i : Fin n, ‖(D i).1‖ ≤ 1 ∧ ((D i).2 = 1 ∨ (D i).2 = -1)

lemma binaryValidDataset_to_validDataset {n d : ℕ}
    {D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ}
    (hD : binaryValidDataset D) : validDataset D := by
  intro i
  refine ⟨(hD i).1, ?_⟩
  rcases (hD i).2 with hy | hy <;> simp [hy]

-- Algorithm 3 joint output measure (f_priv, theta) when running Algorithm 2
noncomputable def alg3Alg2JointMeasure {n d Dproj : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (lam eps c : ℝ) (N : EuclideanSpace ℝ (Fin Dproj) → ℝ) (loss : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → Θ → ℝ)
    (kbarMeas : MeasureTheory.Measure Θ)
    (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin Dproj) × (Fin Dproj → Θ)) :=
  (MeasureTheory.Measure.pi (fun _ : Fin Dproj => kbarMeas)).bind
    (fun θ =>
      (objPerturbMeasure lam (objPerturbDelta n lam eps c) (objPerturbBeta n lam eps c)
        N loss (alg3Dataset φ θ D)).map (fun f => (f, θ)))

-- claim_1: Theorem 2 (thm:objectivepriv) [MAIN]
-- Strict binary labels y in {-1, +1} and global nonnegativity 0 <= loss z.
def claim_1 : Prop :=
  ∀ (n d : ℕ), 0 < n →
  ∀ (lam eps c : ℝ), 0 < lam → 0 < eps → 0 ≤ c →
  ∀ (N : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessN : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (loss dloss ddloss : ℝ → ℝ),
    (∀ f, HasGradientAt N (gradN f) f) →
    (∀ f, HasFDerivAt gradN (hessN f) f) →
    stronglyConvex N 1 →
    (∀ z, 0 ≤ loss z) →
    ConvexOn ℝ Set.univ loss →
    (∀ z, HasDerivAt loss (dloss z) z) →
    (∀ z, HasDerivAt dloss (ddloss z) z) →
    (∀ z, |dloss z| ≤ 1) →
    (∀ z, |ddloss z| ≤ c) →
    let delta : ℝ := objPerturbDelta n lam eps c
    let beta : ℝ := objPerturbBeta n lam eps c
    0 < beta ∧
    0 < lam + delta ∧
    MeasureTheory.Integrable
      (fun b : EuclideanSpace ℝ (Fin d) => Real.exp (-beta * ‖b‖))
      MeasureTheory.volume ∧
    0 < outputPerturbAlpha d beta ∧
    ∀ (D D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
      binaryValidDataset D →
      binaryValidDataset D' →
      datasetAdjacent D D' →
      (∀ b, ∃! f, objPerturbMap lam delta gradN dloss D f = b ∧
        ∀ w, objPerturbObj lam delta N loss D b f ≤ objPerturbObj lam delta N loss D b w) ∧
      (∀ b, ∃! f, objPerturbMap lam delta gradN dloss D' f = b ∧
        ∀ w, objPerturbObj lam delta N loss D' b f ≤ objPerturbObj lam delta N loss D' b w) ∧
      let μ1 := objPerturbMeasure lam delta beta N loss D
      let μ2 := objPerturbMeasure lam delta beta N loss D'
      μ1 Set.univ = 1 ∧ μ2 Set.univ = 1 ∧
      dpPairDef3 eps μ1 μ2 ∧ dpPairDef2 eps μ1 μ2 ∧
      (∃ g1 g2 : EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ f, 0 < g1 f ∧ 0 < g2 f) ∧
        μ1 = MeasureTheory.volume.withDensity (fun f => ENNReal.ofReal (g1 f)) ∧
        μ2 = MeasureTheory.volume.withDensity (fun f => ENNReal.ofReal (g2 f)) ∧
        (∀ f, Real.exp (-eps) ≤ g1 f / g2 f ∧ g1 f / g2 f ≤ Real.exp eps))

-- claim_2: Corollary 2 (cor:lr)
-- Strict binary labels y in {-1, +1}.
def claim_2 : Prop :=
  ∀ (n d : ℕ), 0 < n →
  ∀ (lam eps : ℝ), 0 < lam → 0 < eps →
  ∀ (D D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
    binaryValidDataset D → binaryValidDataset D' → datasetAdjacent D D' →
    let beta1 : ℝ := (n : ℝ) * lam * eps / 2
    let f1 := ermSol lam l2Reg lrLoss D
    let f2 := ermSol lam l2Reg lrLoss D'
    let delta2 : ℝ := objPerturbDelta n lam eps (1 / 4)
    let beta2 : ℝ := objPerturbBeta n lam eps (1 / 4)
    let μ1 := objPerturbMeasure lam delta2 beta2 l2Reg lrLoss D
    let μ2 := objPerturbMeasure lam delta2 beta2 l2Reg lrLoss D'
    outputPerturbMeasure d beta1 f1 Set.univ = 1 ∧
    outputPerturbMeasure d beta1 f2 Set.univ = 1 ∧
    dpPairDef3 eps (outputPerturbMeasure d beta1 f1) (outputPerturbMeasure d beta1 f2) ∧
    dpPairDef2 eps (outputPerturbMeasure d beta1 f1) (outputPerturbMeasure d beta1 f2) ∧
    μ1 Set.univ = 1 ∧ μ2 Set.univ = 1 ∧
    dpPairDef3 eps μ1 μ2 ∧ dpPairDef2 eps μ1 μ2

-- claim_3: Corollary 3 (cor:svm)
-- Strict binary labels y in {-1, +1}.
def claim_3 : Prop :=
  ∀ (n d : ℕ), 0 < n →
  ∀ (lam eps h : ℝ), 0 < lam → 0 < eps → 0 < h →
  ∀ (D D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
    binaryValidDataset D → binaryValidDataset D' → datasetAdjacent D D' →
    let beta1 : ℝ := (n : ℝ) * lam * eps / 2
    let f1 := ermSol lam l2Reg (smoothHingeLoss h) D
    let f2 := ermSol lam l2Reg (smoothHingeLoss h) D'
    let c : ℝ := 3 / (4 * h)
    let delta2 : ℝ := objPerturbDelta n lam eps c
    let beta2 : ℝ := objPerturbBeta n lam eps c
    let μ1 := objPerturbMeasure lam delta2 beta2 l2Reg (smoothHingeLoss h) D
    let μ2 := objPerturbMeasure lam delta2 beta2 l2Reg (smoothHingeLoss h) D'
    outputPerturbMeasure d beta1 f1 Set.univ = 1 ∧
    outputPerturbMeasure d beta1 f2 Set.univ = 1 ∧
    dpPairDef3 eps (outputPerturbMeasure d beta1 f1) (outputPerturbMeasure d beta1 f2) ∧
    dpPairDef2 eps (outputPerturbMeasure d beta1 f1) (outputPerturbMeasure d beta1 f2) ∧
    μ1 Set.univ = 1 ∧ μ2 Set.univ = 1 ∧
    dpPairDef3 eps μ1 μ2 ∧ dpPairDef2 eps μ1 μ2

-- claim_4: Corollary 4 (cor:huber)
-- Strict binary labels y in {-1, +1}.
def claim_4 : Prop :=
  ∀ (n d : ℕ), 0 < n →
  ∀ (lam eps h : ℝ), 0 < lam → 0 < eps → 0 < h →
  ∀ (D D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
    binaryValidDataset D → binaryValidDataset D' → datasetAdjacent D D' →
    let c : ℝ := 1 / (2 * h)
    let delta2 : ℝ := objPerturbDelta n lam eps c
    let beta2 : ℝ := objPerturbBeta n lam eps c
    let μ1 := objPerturbMeasure lam delta2 beta2 l2Reg (huberLoss h) D
    let μ2 := objPerturbMeasure lam delta2 beta2 l2Reg (huberLoss h) D'
    μ1 Set.univ = 1 ∧ μ2 Set.univ = 1 ∧
    dpPairDef3 eps μ1 μ2

-- claim_5: Theorem 3 (thm:sensaccuracy)
-- Dropped unprinted ConvexOn loss, f0 != 0, epsg < 1, delta < 1/2 (kept delta > 0).
-- Added global nonnegativity 0 <= loss z and strict binary labels y in {-1, +1}.
-- Regularization parameter lam > 0 is existentially chosen (as in the proof) to avoid 0/0 at f0 = 0.
-- Holds for any measurable global ERM minimizer selector fStar (no uniqueness needed without convexity).
def claim_5 : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (d n : ℕ), 0 < d → 0 < n →
  ∀ (epsg epsp delta c : ℝ), 0 < epsg → 0 < epsp → 0 < delta → 0 ≤ c →
  ∀ (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [MeasureTheory.IsProbabilityMeasure P],
    (∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ (p.2 = 1 ∨ p.2 = -1)) →
  ∀ (loss dloss : ℝ → ℝ),
    (∀ z, 0 ≤ loss z) →
    (∀ z, HasDerivAt loss (dloss z) z) →
    (∀ z, |dloss z| ≤ 1) →
    LipschitzWith c.toNNReal dloss →
  ∀ (f0 : EuclideanSpace ℝ (Fin d)),
    (n : ℝ) > C * max
      (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
      (max
        ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp))
        ((d : ℝ) * Real.log ((d : ℝ) / delta) * Real.sqrt c * ‖f0‖ ^ 2 /
          (epsg ^ ((3 : ℝ) / 2) * epsp))) →
    ∃ lam : ℝ, 0 < lam ∧
      let beta : ℝ := (n : ℝ) * lam * epsp / 2
      ∀ (fStar : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d)),
        Measurable fStar →
        (∀ D, validDataset D → ∀ f, ermObj lam l2Reg loss D (fStar D) ≤ ermObj lam l2Reg loss D f) →
        ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (outputPerturbMeasure d beta 0)).real
          {p | expectedLoss P loss (fStar p.1 + p.2) ≤ expectedLoss P loss f0 + epsg} ≥
          1 - 2 * delta

-- claim_6: Lemma 5 (lem:trainerrorobj) -- AS PRINTED
-- Dropped unprinted second-derivative bound |loss''| <= c.
-- Keeps epsp instead of epsp' in the denominator (genuine printed erratum).
def claim_6 : Prop :=
  ∀ (n d : ℕ), 0 < n → 0 < d →
  ∀ (lam eps c delta : ℝ), 0 < lam → 0 < eps → 0 ≤ c → 0 < delta →
    0 < objPerturbEpsPrime n lam eps c →
  ∀ (N : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradN : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (loss dloss : ℝ → ℝ),
    (∀ f, HasGradientAt N (gradN f) f) →
    stronglyConvex N 1 →
    (∀ z, 0 ≤ loss z) →
    ConvexOn ℝ Set.univ loss →
    (∀ z, HasDerivAt loss (dloss z) z) →
    (∀ z, |dloss z| ≤ 1) →
  ∀ (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
    binaryValidDataset D →
  ∀ (fStar : EuclideanSpace ℝ (Fin d)),
    (∀ f, ermObj lam N loss D fStar ≤ ermObj lam N loss D f) →
    let beta : ℝ := objPerturbEpsPrime n lam eps c / 2
    let bound : ℝ :=
      4 * (d : ℝ) ^ 2 * (Real.log ((d : ℝ) / delta)) ^ 2 /
        (lam * (n : ℝ) ^ 2 * eps ^ 2)
    (objPerturbMeasure lam 0 beta N loss D).real
      {f | ermObj lam N loss D f ≤ ermObj lam N loss D fStar + bound} ≥ 1 - delta

-- claim_7: Theorem 4 (thm:objaccuracy)
-- Dropped unprinted f0 != 0 and delta < 1/2 (kept delta > 0).
-- Uses existential lam > 0 (as in the proof) to avoid 0/0 junk at f0 = 0.
def claim_7 : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (d n : ℕ), 0 < d → 0 < n →
  ∀ (epsg epsp delta c : ℝ), 0 < epsg → 0 < epsp → 0 < delta → 0 ≤ c →
  ∀ (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [MeasureTheory.IsProbabilityMeasure P],
    (∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ (p.2 = 1 ∨ p.2 = -1)) →
  ∀ (loss dloss ddloss : ℝ → ℝ),
    (∀ z, 0 ≤ loss z) →
    ConvexOn ℝ Set.univ loss →
    (∀ z, HasDerivAt loss (dloss z) z) →
    (∀ z, HasDerivAt dloss (ddloss z) z) →
    (∀ z, |dloss z| ≤ 1) →
    (∀ z, |ddloss z| ≤ c) →
  ∀ (f0 : EuclideanSpace ℝ (Fin d)),
    (n : ℝ) > C * max
      (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
      (max
        (c * ‖f0‖ ^ 2 / (epsg * epsp))
        ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp))) →
    ∃ lam : ℝ, 0 < lam ∧
      let beta : ℝ := objPerturbBeta n lam epsp c
      ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (outputPerturbMeasure d beta 0)).real
        {p | expectedLoss P loss (alg2Out lam epsp c loss p.1 p.2) ≤
          expectedLoss P loss f0 + epsg} ≥ 1 - 2 * delta

-- claim_8: Corollary 5 (cor:accuracylr) -- AS PRINTED
-- Preserves printed symbol C (shared with item 1) instead of C_2 in item 2.
-- Dropped unprinted f0 != 0, delta < 1/2 (kept delta > 0), epsg < 1 (kept epsg > 0).
def claim_8 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ (d n : ℕ), 0 < d → 0 < n →
    ∀ (epsg epsp delta : ℝ), 0 < epsg → 0 < epsp → 0 < delta →
    ∀ (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
      [MeasureTheory.IsProbabilityMeasure P],
      (∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ (p.2 = 1 ∨ p.2 = -1)) →
    ∀ (f0 : EuclideanSpace ℝ (Fin d)),
      (n : ℝ) > C * max
        (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
        (max
          ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp))
          ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ ^ 2 /
            (epsg ^ ((3 : ℝ) / 2) * epsp))) →
      let lam : ℝ := epsg / ‖f0‖ ^ 2
      let beta : ℝ := (n : ℝ) * lam * epsp / 2
      ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (outputPerturbMeasure d beta 0)).real
        {p | expectedLoss P lrLoss (alg1Out lam lrLoss p.1 p.2) ≤
          expectedLoss P lrLoss f0 + epsg} ≥ 1 - delta) ∧
    (∀ (d n : ℕ), 0 < d → 0 < n →
    ∀ (epsg epsp delta : ℝ), 0 < epsg → 0 < epsp → 0 < delta →
    ∀ (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
      [MeasureTheory.IsProbabilityMeasure P],
      (∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ (p.2 = 1 ∨ p.2 = -1)) →
    ∀ (f0 : EuclideanSpace ℝ (Fin d)),
      (n : ℝ) > C * max
        (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
        (max
          (‖f0‖ ^ 2 / (epsg * epsp))
          ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp))) →
      let lam : ℝ := epsg / ‖f0‖ ^ 2
      let beta : ℝ := objPerturbBeta n lam epsp (1 / 4)
      ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (outputPerturbMeasure d beta 0)).real
        {p | expectedLoss P lrLoss (alg2Out lam epsp (1 / 4) lrLoss p.1 p.2) ≤
          expectedLoss P lrLoss f0 + epsg} ≥ 1 - delta)

-- claim_9: Corollary 6 (cor:accuracysvm) -- AS PRINTED
-- Preserves printed symbol C instead of C_2 and c = 1/4 unconditionally (NO h <= 1).
-- Dropped unprinted f0 != 0 and delta < 1/2 (kept delta > 0).
def claim_9 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ (d n : ℕ), 0 < d → 0 < n →
    ∀ (epsg epsp delta h : ℝ),
      0 < epsg → 0 < epsp → 0 < delta → 0 < h →
    ∀ (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
      [MeasureTheory.IsProbabilityMeasure P],
      (∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ (p.2 = 1 ∨ p.2 = -1)) →
    ∀ (f0 : EuclideanSpace ℝ (Fin d)),
      (n : ℝ) > C * max
        (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
        (max
          ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp))
          ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ ^ 2 /
            (Real.sqrt h * epsg ^ ((3 : ℝ) / 2) * epsp))) →
      let lam : ℝ := epsg / ‖f0‖ ^ 2
      let beta : ℝ := (n : ℝ) * lam * epsp / 2
      ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (outputPerturbMeasure d beta 0)).real
        {p | expectedLoss P (huberLoss h) (alg1Out lam (huberLoss h) p.1 p.2) ≤
          expectedLoss P (huberLoss h) f0 + epsg} ≥ 1 - delta) ∧
    (∀ (d n : ℕ), 0 < d → 0 < n →
    ∀ (epsg epsp delta h : ℝ),
      0 < epsg → 0 < epsp → 0 < delta → 0 < h →
    ∀ (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
      [MeasureTheory.IsProbabilityMeasure P],
      (∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ (p.2 = 1 ∨ p.2 = -1)) →
    ∀ (f0 : EuclideanSpace ℝ (Fin d)),
      (n : ℝ) > C * max
        (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
        (max
          (‖f0‖ ^ 2 / (h * epsg * epsp))
          ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp))) →
      let lam : ℝ := epsg / ‖f0‖ ^ 2
      let beta : ℝ := objPerturbBeta n lam epsp (1 / 4)
      ((MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (outputPerturbMeasure d beta 0)).real
        {p | expectedLoss P (huberLoss h) (alg2Out lam epsp (1 / 4) (huberLoss h) p.1 p.2) ≤
          expectedLoss P (huberLoss h) f0 + epsg} ≥ 1 - delta)

-- claim_10: Theorem 5 (thm:ker:priv) -- AS PRINTED
-- Covers BOTH Algorithm 1 and Algorithm 2 branches of Algorithm 3,
-- drops unprinted |loss''| <= 1/4, uses Definition 2 density DP (dpPairDef2),
-- and restricts binary labels to y in {-1, +1}.
def claim_10 : Prop :=
  ∀ (n d Dproj : ℕ), 0 < n → 0 < d → 0 < Dproj →
  ∀ (lam eps zeta : ℝ), 0 < lam → 0 < eps → 0 < zeta →
  ∀ (Θ : Type) [MeasurableSpace Θ]
    (kbarMeas : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure kbarMeas]
    (kbar : Θ → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → Θ → ℝ),
    (∃ B : ℝ, ∀ θ, 0 ≤ kbar θ ∧ kbar θ ≤ B) →
    (∀ x x' h, k (x + h) (x' + h) = k x x') →
    (∀ (m : ℕ) (xs : Fin m → EuclideanSpace ℝ (Fin d)) (cs : Fin m → ℝ),
      0 ≤ ∑ i : Fin m, ∑ j : Fin m, cs i * cs j * k (xs i) (xs j)) →
    (∀ x x', k x x' = ∫ θ, φ x θ * φ x' θ ∂kbarMeas) →
    (∀ x θ, ‖x‖ ≤ 1 → |φ x θ| ≤ zeta) →
    (∀ x, Measurable (fun θ => φ x θ)) →
  ∀ (loss dloss : ℝ → ℝ),
    (∀ z, 0 ≤ loss z) →
    ConvexOn ℝ Set.univ loss →
    (∀ z, HasDerivAt loss (dloss z) z) →
    (∀ z, |dloss z| ≤ 1) →
  ∀ (D D' : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
    binaryValidDataset D → binaryValidDataset D' → datasetAdjacent D D' →
    dpPairDef2 eps
      (alg3Alg1JointMeasure (Dproj := Dproj) lam eps l2Reg loss φ kbarMeas D)
      (alg3Alg1JointMeasure (Dproj := Dproj) lam eps l2Reg loss φ kbarMeas D') ∧
    (∀ (c : ℝ) (ddloss : ℝ → ℝ), 0 ≤ c →
      (∀ z, HasDerivAt dloss (ddloss z) z) →
      (∀ z, |ddloss z| ≤ c) →
      dpPairDef2 eps
        (alg3Alg2JointMeasure (Dproj := Dproj) lam eps c l2Reg loss φ kbarMeas D)
        (alg3Alg2JointMeasure (Dproj := Dproj) lam eps c l2Reg loss φ kbarMeas D'))

-- claim_11: Theorem 8 (thm:tune:priv)
-- Releases ONLY the selected classifier f_{i*} (tuneOutputMeasure), NOT (f_1,...,f_m,i).
def claim_11 : Prop :=
  ∀ (m s : ℕ), 0 < m → 0 < s →
  ∀ (eps : ℝ), 0 < eps →
  ∀ (F X Y : Type*) [MeasurableSpace F] [DecidableEq Y]
    (learners : Fin m → (Fin s → X × Y) → MeasureTheory.Measure F)
    (pred : F → X → Y),
    (∀ j B, MeasureTheory.IsProbabilityMeasure (learners j B)) →
    (∀ (B : Fin s → X × Y), Measurable (fun f : F => mistakeCount pred f B)) →
    (∀ j B B', (∃ r : Fin s, ∀ t : Fin s, t ≠ r → B' t = B t) →
      dpPairDef3 eps (learners j B) (learners j B') ∧
      dpPairDef2 eps (learners j B) (learners j B')) →
  ∀ (blocks blocks' : Fin m → Fin s → X × Y) (val val' : Fin s → X × Y),
    partitionedAdjacent blocks blocks' val val' →
    let ν1 := tuneOutputMeasure eps learners pred blocks val
    let ν2 := tuneOutputMeasure eps learners pred blocks' val'
    ν1 Set.univ = 1 ∧ ν2 Set.univ = 1 ∧
    dpPairDef3 eps ν1 ν2 ∧ dpPairDef2 eps ν1 ν2

-- === MODULE: M14_FixProvesA.lean ===
-- ============================================================================
-- Direct transfer proofs for claim_1 (Thm 2), claim_2 (Cor 2), claim_3 (Cor 3),
-- claim_4 (Cor 4), and claim_11 (Thm 8).
-- ============================================================================

-- Theorem 2 (thm:objectivepriv) [MAIN]
theorem prove_claim_1 : claim_1 := by
  intro n d hn lam eps c hlam heps hc N gradN hessN loss dloss ddloss
    hN hgradN hsc _hnn hconv hloss hdloss hlip hddlip
  obtain ⟨hb, hld, hint, halpha, hrest⟩ :=
    aux_prove_claim_4 n d hn lam eps c hlam heps hc N gradN hessN loss dloss ddloss
      hN hgradN hsc hconv hloss hdloss hlip hddlip
  exact ⟨hb, hld, hint, halpha, fun D D' hD hD' hadj =>
    hrest D D' (binaryValidDataset_to_validDataset hD) (binaryValidDataset_to_validDataset hD') hadj⟩

-- Corollary 2 (cor:lr)
theorem prove_claim_2 : claim_2 := by
  intro n d hn lam eps hlam heps D D' hD hD' hadj
  exact aux_prove_claim_6 n d hn lam eps hlam heps D D'
    (binaryValidDataset_to_validDataset hD) (binaryValidDataset_to_validDataset hD') hadj

-- Corollary 3 (cor:svm)
theorem prove_claim_3 : claim_3 := by
  intro n d hn lam eps h hn_lam heps hh D D' hD hD' hadj
  exact aux_prove_claim_7 n d hn lam eps h hn_lam heps hh D D'
    (binaryValidDataset_to_validDataset hD) (binaryValidDataset_to_validDataset hD') hadj

-- Corollary 4 (cor:huber)
theorem prove_claim_4 : claim_4 := by
  intro n d hn lam eps h hlam heps hh D D' hD hD' hadj
  exact aux_prove_claim_8 n d hn lam eps h hlam heps hh D D'
    (binaryValidDataset_to_validDataset hD) (binaryValidDataset_to_validDataset hD') hadj

-- Theorem 8 (thm:tune:priv) — output classifier only
theorem prove_claim_11 : claim_11 := by
  intro m s hm hs eps heps F X Y _ _ learners pred hprob hmeas hdp blocks blocks' val val' hadj
  obtain ⟨_, _, hν1, hν2, _, _, hdp3, hdp2⟩ :=
    aux_prove_claim_17 m s hm hs eps heps F X Y learners pred hprob hmeas hdp
      blocks blocks' val val' hadj
  exact ⟨hν1, hν2, hdp3, hdp2⟩

-- === MODULE: M15_FixThm3.lean ===
-- ============================================================================
-- Helper lemmas & proof for claim_5 (Theorem 3)
-- ============================================================================

lemma valid_ae_of_binary_ae {d : ℕ}
    {P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hbin : ∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ (p.2 = 1 ∨ p.2 = -1)) :
    ∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1 := by
  filter_upwards [hbin] with p hp
  refine ⟨hp.1, ?_⟩
  rcases hp.2 with hy | hy <;> simp [hy]

lemma loss_lip_of_deriv_le_one {loss dloss : ℝ → ℝ}
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (hlip : ∀ z, |dloss z| ≤ 1) :
    ∀ z1 z2 : ℝ, |loss z1 - loss z2| ≤ |z1 - z2| := fun z1 z2 => by
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hloss z).differentiableAt)
    (fun z _ => by rw [(hloss z).deriv, Real.norm_eq_abs]; exact hlip z)
    convex_univ (Set.mem_univ z2) (Set.mem_univ z1)
  simpa [Real.norm_eq_abs] using hmvt

lemma expectedLoss_lip_of_deriv_le_one {d : ℕ}
    (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [MeasureTheory.IsProbabilityMeasure P]
    (hvalid : ∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1)
    {loss dloss : ℝ → ℝ}
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (hlip : ∀ z, |dloss z| ≤ 1)
    (f g : EuclideanSpace ℝ (Fin d)) :
    |expectedLoss P loss f - expectedLoss P loss g| ≤ ‖f - g‖ := by
  have hll := loss_lip_of_deriv_le_one hloss hlip
  have hlc : Continuous loss := continuous_iff_continuousAt.mpr fun z => (hloss z).continuousAt
  have hint : ∀ w : EuclideanSpace ℝ (Fin d),
      MeasureTheory.Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => loss (p.2 * inner ℝ w p.1)) P := by
    intro w
    refine MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (|loss 0| + ‖w‖))
      (hlc.comp (continuous_snd.mul (continuous_const.inner continuous_fst))).aestronglyMeasurable ?_
    filter_upwards [hvalid] with p hp
    rw [Real.norm_eq_abs]
    have h1 := hll (p.2 * inner ℝ w p.1) 0
    have h2 : |p.2 * inner ℝ w p.1| ≤ ‖w‖ := by
      rw [abs_mul]
      calc |p.2| * |inner ℝ w p.1|
          ≤ 1 * (‖w‖ * ‖p.1‖) := mul_le_mul hp.2 (abs_real_inner_le_norm w p.1) (abs_nonneg _) zero_le_one
        _ ≤ 1 * (‖w‖ * 1) := by gcongr; exact hp.1
        _ = ‖w‖ := by ring
    have htri : |loss (p.2 * inner ℝ w p.1)| ≤ |loss 0| + |loss (p.2 * inner ℝ w p.1) - loss 0| := by
      have := abs_add_le (loss 0) (loss (p.2 * inner ℝ w p.1) - loss 0)
      simpa using this
    rw [sub_zero] at h1
    linarith
  dsimp only [expectedLoss]
  rw [← MeasureTheory.integral_sub (hint f) (hint g)]
  calc |∫ p, (loss (p.2 * inner ℝ f p.1) - loss (p.2 * inner ℝ g p.1)) ∂P|
      ≤ ∫ p, |loss (p.2 * inner ℝ f p.1) - loss (p.2 * inner ℝ g p.1)| ∂P := by
        simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ => loss (p.2 * inner ℝ f p.1) - loss (p.2 * inner ℝ g p.1))
    _ ≤ ∫ _p, ‖f - g‖ ∂P := by
        refine MeasureTheory.integral_mono_ae ((hint f).sub (hint g)).abs (MeasureTheory.integrable_const _) ?_
        filter_upwards [hvalid] with p hp
        calc |loss (p.2 * inner ℝ f p.1) - loss (p.2 * inner ℝ g p.1)|
            ≤ |p.2 * inner ℝ f p.1 - p.2 * inner ℝ g p.1| := hll _ _
          _ = |p.2| * |inner ℝ (f - g) p.1| := by rw [← mul_sub, ← inner_sub_left, abs_mul]
          _ ≤ 1 * (‖f - g‖ * ‖p.1‖) := mul_le_mul hp.2 (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
          _ ≤ 1 * (‖f - g‖ * 1) := by gcongr; exact hp.1
          _ = ‖f - g‖ := by ring
    _ = ‖f - g‖ := by simp

lemma empLoss_lip_of_deriv_le_one {n d : ℕ} (hn : 0 < n)
    {D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ} (hD : validDataset D)
    {loss dloss : ℝ → ℝ}
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (hlip : ∀ z, |dloss z| ≤ 1)
    (f g : EuclideanSpace ℝ (Fin d)) :
    |(1 / (n : ℝ)) * ∑ i : Fin n, loss ((D i).2 * inner ℝ f (D i).1) -
     (1 / (n : ℝ)) * ∑ i : Fin n, loss ((D i).2 * inner ℝ g (D i).1)| ≤ ‖f - g‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hll := loss_lip_of_deriv_le_one hloss hlip
  rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos), ← Finset.sum_sub_distrib]
  calc (1 / (n : ℝ)) * |∑ i : Fin n, (loss ((D i).2 * inner ℝ f (D i).1) - loss ((D i).2 * inner ℝ g (D i).1))|
      ≤ (1 / (n : ℝ)) * ∑ i : Fin n, |loss ((D i).2 * inner ℝ f (D i).1) - loss ((D i).2 * inner ℝ g (D i).1)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, ‖f - g‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        calc |loss ((D i).2 * inner ℝ f (D i).1) - loss ((D i).2 * inner ℝ g (D i).1)|
            ≤ |(D i).2 * inner ℝ f (D i).1 - (D i).2 * inner ℝ g (D i).1| := hll _ _
          _ = |(D i).2| * |inner ℝ (f - g) (D i).1| := by rw [← mul_sub, ← inner_sub_left, abs_mul]
          _ ≤ 1 * (‖f - g‖ * ‖(D i).1‖) := mul_le_mul (hD i).2 (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
          _ ≤ 1 * (‖f - g‖ * 1) := by gcongr; exact (hD i).1
          _ = ‖f - g‖ := by ring
    _ = ‖f - g‖ := by simp [hn_pos.ne']

lemma ermObj_min_norm_le {n d : ℕ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam)
    {loss dloss : ℝ → ℝ}
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (hlip : ∀ z, |dloss z| ≤ 1)
    {D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ} (hD : validDataset D)
    {fStar : EuclideanSpace ℝ (Fin d)}
    (hmin : ∀ f, ermObj lam l2Reg loss D fStar ≤ ermObj lam l2Reg loss D f) :
    ‖fStar‖ ≤ 2 / lam := by
  have h0 := hmin 0
  dsimp only [ermObj, l2Reg] at h0
  simp only [norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h0
  have hemp := empLoss_lip_of_deriv_le_one hn hD hloss hlip 0 fStar
  rw [zero_sub, norm_neg] at hemp
  have hdiff : (lam / 2) * ‖fStar‖ ^ 2 ≤ ‖fStar‖ := by
    have := (le_abs_self _).trans hemp
    linarith
  by_cases hz : ‖fStar‖ = 0
  · rw [hz]; positivity
  · have hpos : 0 < ‖fStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hmul : lam * ‖fStar‖ ≤ 2 := by nlinarith
    rwa [le_div_iff₀' hlam]

lemma outputPerturbMeasure_norm_bad_le {d : ℕ} (hd : 0 < d) {beta delta : ℝ}
    (hbeta : 0 < beta) (hdelta : 0 < delta) :
    let R : ℝ := (d : ℝ) / beta * Real.log ((d : ℝ) / delta)
    outputPerturbMeasure d beta 0 {b : EuclideanSpace ℝ (Fin d) | R ≤ ‖b‖} ≤
      ENNReal.ofReal delta := by
  intro R
  have hmap := outputPerturbMeasure_norm_eq_gamma hd hbeta
  obtain ⟨_, hgamma_univ, htail⟩ := aux_prove_claim_9 d hd (1 / beta) delta (by positivity) hdelta
  have hR_eq : (d : ℝ) * (1 / beta) * Real.log ((d : ℝ) / delta) = R := by
    dsimp only [R]; ring
  rw [hR_eq] at htail
  have hset : outputPerturbMeasure d beta 0 {b : EuclideanSpace ℝ (Fin d) | R ≤ ‖b‖} =
      gammaMeasure d (1 / beta) (Set.Iio R)ᶜ := by
    have hm_norm : Measurable (fun b : EuclideanSpace ℝ (Fin d) => ‖b‖) := continuous_norm.measurable
    have hIio : MeasurableSet (Set.Iio R)ᶜ := measurableSet_Iio.compl
    rw [← hmap, MeasureTheory.Measure.map_apply hm_norm hIio]
    congr 1; ext b; simp [not_lt]
  haveI : MeasureTheory.IsProbabilityMeasure (gammaMeasure d (1 / beta)) := ⟨hgamma_univ⟩
  rw [hset]
  have hcompl : (gammaMeasure d (1 / beta)).real (Set.Iio R)ᶜ ≤ delta := by
    have hu := MeasureTheory.measureReal_union disjoint_compl_right (measurableSet_Iio (a := R)).compl
      (μ := gammaMeasure d (1 / beta))
    rw [Set.union_compl_self, MeasureTheory.probReal_univ] at hu
    linarith
  have hfin : gammaMeasure d (1 / beta) (Set.Iio R)ᶜ ≠ ⊤ := MeasureTheory.measure_ne_top _ _
  calc gammaMeasure d (1 / beta) (Set.Iio R)ᶜ
      = ENNReal.ofReal ((gammaMeasure d (1 / beta)).real (Set.Iio R)ᶜ) := by
        rw [MeasureTheory.Measure.real, ENNReal.ofReal_toReal hfin]
    _ ≤ ENNReal.ofReal delta := ENNReal.ofReal_le_ofReal hcompl

lemma peel_nat_bound (k : ℕ) :
    2 * (2 : ℝ) ^ k * Real.sqrt (2 * ((k : ℝ) + 3)) - ((2 : ℝ) ^ k) ^ 2 / 4 ≤ 100 := by
  by_cases hk : k < 5
  · interval_cases k
    · have hsq : Real.sqrt (2 * (((0 : ℕ) : ℝ) + 3)) ≤ 3 := by
        rw [Real.sqrt_le_iff]; norm_num
      norm_num at hsq ⊢; linarith
    · have hsq : Real.sqrt (2 * (((1 : ℕ) : ℝ) + 3)) ≤ 3 := by
        rw [Real.sqrt_le_iff]; norm_num
      norm_num at hsq ⊢; linarith
    · have hsq : Real.sqrt (2 * (((2 : ℕ) : ℝ) + 3)) ≤ 4 := by
        rw [Real.sqrt_le_iff]; norm_num
      norm_num at hsq ⊢; linarith
    · have hsq : Real.sqrt (2 * (((3 : ℕ) : ℝ) + 3)) ≤ 4 := by
        rw [Real.sqrt_le_iff]; norm_num
      norm_num at hsq ⊢; linarith
    · have hsq : Real.sqrt (2 * (((4 : ℕ) : ℝ) + 3)) ≤ 4 := by
        rw [Real.sqrt_le_iff]; norm_num
      norm_num at hsq ⊢; linarith
  · push_neg at hk
    have hpow : 128 * ((k : ℝ) + 3) ≤ ((2 : ℝ) ^ k) ^ 2 := by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        push_cast
        have h4m : (128 : ℝ) ≤ ((2 : ℝ) ^ m) ^ 2 := by
          have h1 : (32 : ℝ) ≤ (2 : ℝ) ^ m := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
            norm_num at this ⊢; exact this
          nlinarith
        have hstep : ((2 : ℝ) ^ (m + 1)) ^ 2 = 4 * ((2 : ℝ) ^ m) ^ 2 := by ring
        rw [hstep]; linarith
    have hsq : Real.sqrt (2 * ((k : ℝ) + 3)) ≤ (2 : ℝ) ^ k / 8 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith⟩
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]

lemma uniform_conv_peeled {d n : ℕ} (hn : 0 < n) {lam delta : ℝ}
    (hlam : 0 < lam) (hdelta : 0 < delta) (hdelta2 : delta < 1 / 2)
    (P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [MeasureTheory.IsProbabilityMeasure P]
    (hvalid : ∀ᵐ p ∂P, ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1)
    {loss dloss : ℝ → ℝ}
    (hloss : ∀ z, HasDerivAt loss (dloss z) z)
    (hlip : ∀ z, |dloss z| ≤ 1) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => P)
    let empLoss (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (f : EuclideanSpace ℝ (Fin d)) : ℝ :=
      (1 / (n : ℝ)) * ∑ i : Fin n, loss ((D i).2 * inner ℝ f (D i).1)
    let good : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
      {D | ∀ f : EuclideanSpace ℝ (Fin d),
        (expectedLoss P loss f - expectedLoss P loss 0) - (empLoss D f - empLoss D 0) ≤
          (lam / 2) * ‖f‖ ^ 2 + 210 * Real.log (1 / delta) / (lam * (n : ℝ))}
    μn goodᶜ ≤ ENNReal.ofReal (delta / 2) := by
  intro μn empLoss good
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_gt : (0.69 : ℝ) < Real.log (1 / delta) := by
    have h2 : (2 : ℝ) < 1 / delta := by rw [lt_div_iff₀ hdelta]; linarith
    have := Real.log_lt_log (by norm_num) h2
    linarith [Real.log_two_gt_d9]
  let r (k : ℕ) : ℝ := (2 : ℝ) ^ k / (lam * Real.sqrt (n : ℝ))
  let δk (k : ℕ) : ℝ := delta / (2 : ℝ) ^ (k + 2)
  let goodK (k : ℕ) : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {D | ∀ f, ‖f - 0‖ ≤ r k →
      (expectedLoss P loss f - expectedLoss P loss 0) - (empLoss D f - empLoss D 0) ≤
        (r k / Real.sqrt (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / δk k)))}
  have hsub : goodᶜ ⊆ ⋃ k : ℕ, (goodK k)ᶜ := by
    intro D hD
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_not] at hnot
    apply hD
    intro f
    have hlogk : ∀ k : ℕ, Real.log (1 / δk k) = Real.log (1 / delta) + ((k : ℝ) + 2) * Real.log 2 := by
      intro k
      dsimp only [δk]
      rw [show 1 / (delta / (2 : ℝ) ^ (k + 2)) = (1 / delta) * (2 : ℝ) ^ (k + 2) by
            field_simp [hdelta.ne'],
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hrad_bd : ∀ k : ℕ,
        (r k / Real.sqrt (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / δk k))) ≤
          (lam / 2) * (r k / 2) ^ 2 + 210 * Real.log (1 / delta) / (lam * (n : ℝ)) := by
      intro k
      have hrk_eq : r k / Real.sqrt (n : ℝ) = (2 : ℝ) ^ k / (lam * (n : ℝ)) := by
        dsimp only [r]; field_simp [hlam.ne', hsqn_pos.ne']
        rw [Real.sq_sqrt hn_pos.le]
      have hsq_split : Real.sqrt (2 * Real.log (1 / δk k)) ≤
          Real.sqrt (2 * Real.log (1 / delta)) + Real.sqrt (2 * ((k : ℝ) + 2)) := by
        rw [hlogk k]
        calc Real.sqrt (2 * (Real.log (1 / delta) + ((k : ℝ) + 2) * Real.log 2))
            ≤ Real.sqrt (2 * Real.log (1 / delta) + 2 * ((k : ℝ) + 2)) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ ≤ Real.sqrt (2 * Real.log (1 / delta)) + Real.sqrt (2 * ((k : ℝ) + 2)) := by
              rw [Real.sqrt_le_iff]
              refine ⟨by positivity, ?_⟩
              nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (1 / delta)),
                Real.sq_sqrt (by positivity : 0 ≤ 2 * ((k : ℝ) + 2)),
                mul_nonneg (Real.sqrt_nonneg (2 * Real.log (1 / delta)))
                  (Real.sqrt_nonneg (2 * ((k : ℝ) + 2)))]
      set A : ℝ := 2 + Real.sqrt (2 * Real.log (1 / delta))
      set B : ℝ := Real.sqrt (2 * ((k : ℝ) + 2))
      have hterm1 : ((2 : ℝ) ^ k / (lam * (n : ℝ))) * A ≤
          ((2 : ℝ) ^ k) ^ 2 / (16 * lam * (n : ℝ)) + 4 * A ^ 2 / (lam * (n : ℝ)) := by
        have hsq_amgm : 0 ≤ ((2 : ℝ) ^ k / 4 - 2 * A) ^ 2 := sq_nonneg _
        have hln : 0 < lam * (n : ℝ) := by positivity
        rw [show ((2 : ℝ) ^ k / (lam * (n : ℝ))) * A = ((2 : ℝ) ^ k * A) / (lam * (n : ℝ)) by ring,
          show ((2 : ℝ) ^ k) ^ 2 / (16 * lam * (n : ℝ)) + 4 * A ^ 2 / (lam * (n : ℝ)) =
            (((2 : ℝ) ^ k) ^ 2 / 16 + 4 * A ^ 2) / (lam * (n : ℝ)) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hln.le
      have hterm2 : ((2 : ℝ) ^ k / (lam * (n : ℝ))) * B - ((2 : ℝ) ^ k) ^ 2 / (16 * lam * (n : ℝ)) ≤
          100 / (lam * (n : ℝ)) := by
        have hln : 0 < lam * (n : ℝ) := by positivity
        have hpeel : (2 : ℝ) ^ k * B - ((2 : ℝ) ^ k) ^ 2 / 16 ≤ 100 := by
          cases k with
          | zero =>
            have h0 : B ≤ 2 := by dsimp only [B]; rw [Real.sqrt_le_iff]; norm_num
            norm_num at h0 ⊢
          | succ m =>
            have hpm := peel_nat_bound m
            have hm_B : B ≤ Real.sqrt (2 * ((m : ℝ) + 3)) := by
              dsimp only [B]; apply Real.sqrt_le_sqrt; push_cast; linarith
            have heq1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
            have heq2 : ((2 : ℝ) ^ (m + 1)) ^ 2 / 16 = ((2 : ℝ) ^ m) ^ 2 / 4 := by ring
            rw [heq2, heq1]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
        calc ((2 : ℝ) ^ k / (lam * (n : ℝ))) * B - ((2 : ℝ) ^ k) ^ 2 / (16 * lam * (n : ℝ))
            = ((2 : ℝ) ^ k * B - ((2 : ℝ) ^ k) ^ 2 / 16) / (lam * (n : ℝ)) := by ring
          _ ≤ 100 / (lam * (n : ℝ)) := div_le_div_of_nonneg_right hpeel hln.le
      have hA_sq : 4 * A ^ 2 + 100 ≤ 210 * Real.log (1 / delta) := by
        have hsq2 : (Real.sqrt (2 * Real.log (1 / delta))) ^ 2 = 2 * Real.log (1 / delta) :=
          Real.sq_sqrt (by linarith)
        have h2a : A ^ 2 ≤ 2 * (4 + 2 * Real.log (1 / delta)) := by
          dsimp only [A]; nlinarith [sq_nonneg (2 - Real.sqrt (2 * Real.log (1 / delta)))]
        linarith
      have hreg_eq : (lam / 2) * (r k / 2) ^ 2 = ((2 : ℝ) ^ k) ^ 2 / (8 * lam * (n : ℝ)) := by
        dsimp only [r]; field_simp [hlam.ne', hsqn_pos.ne']
        rw [Real.sq_sqrt hn_pos.le]; ring
      rw [hrk_eq, hreg_eq]
      calc ((2 : ℝ) ^ k / (lam * (n : ℝ))) * (2 + Real.sqrt (2 * Real.log (1 / δk k)))
          ≤ ((2 : ℝ) ^ k / (lam * (n : ℝ))) * (A + B) := by
            apply mul_le_mul_of_nonneg_left (by dsimp only [A, B]; linarith) (by positivity)
        _ = ((2 : ℝ) ^ k / (lam * (n : ℝ))) * A + ((2 : ℝ) ^ k / (lam * (n : ℝ))) * B := by ring
        _ ≤ (((2 : ℝ) ^ k) ^ 2 / (16 * lam * (n : ℝ)) + 4 * A ^ 2 / (lam * (n : ℝ))) +
            (((2 : ℝ) ^ k) ^ 2 / (16 * lam * (n : ℝ)) + 100 / (lam * (n : ℝ))) := by
            linarith [hterm1, hterm2]
        _ = ((2 : ℝ) ^ k) ^ 2 / (8 * lam * (n : ℝ)) + (4 * A ^ 2 + 100) / (lam * (n : ℝ)) := by ring
        _ ≤ ((2 : ℝ) ^ k) ^ 2 / (8 * lam * (n : ℝ)) + 210 * Real.log (1 / delta) / (lam * (n : ℝ)) := by
            linarith [div_le_div_of_nonneg_right hA_sq (by positivity : 0 ≤ lam * (n : ℝ))]
    by_cases h0 : ‖f‖ ≤ r 0
    · have h := hnot 0 f (by simpa using h0)
      have hr0_eq : (r 0 / Real.sqrt (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / δk 0))) ≤
          210 * Real.log (1 / delta) / (lam * (n : ℝ)) := by
        have hln : 0 < lam * (n : ℝ) := by positivity
        have hlk0 : Real.log (1 / δk 0) ≤ Real.log (1 / delta) + 2 := by
          rw [hlogk 0]; push_cast; linarith
        have hsq0 : Real.sqrt (2 * Real.log (1 / δk 0)) ≤ 2 * Real.log (1 / delta) + 2 := by
          rw [Real.sqrt_le_iff]; refine ⟨by linarith, ?_⟩
          nlinarith [sq_nonneg (Real.log (1 / delta))]
        have h1' : r 0 / Real.sqrt (n : ℝ) = 1 / (lam * (n : ℝ)) := by
          dsimp only [r]; simp only [pow_zero]; field_simp [hlam.ne', hsqn_pos.ne']
          rw [Real.sq_sqrt hn_pos.le]
        rw [h1', show 1 / (lam * (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / δk 0))) =
            (2 + Real.sqrt (2 * Real.log (1 / δk 0))) / (lam * (n : ℝ)) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hln.le
      exact h.trans (hr0_eq.trans (by nlinarith [sq_nonneg ‖f‖]))
    · push_neg at h0
      have hex_k : ∃ k : ℕ, ‖f‖ ≤ r k := by
        obtain ⟨m, hm⟩ := exists_nat_gt (‖f‖ * (lam * Real.sqrt (n : ℝ)))
        refine ⟨m, ?_⟩
        dsimp only [r]
        rw [le_div_iff₀ (by positivity)]
        have hlt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
        linarith
      let k := Nat.find hex_k
      have hk_le : ‖f‖ ≤ r k := Nat.find_spec hex_k
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 => by
        rw [hk0] at hk_le; linarith
      have hk_gt : r (k - 1) < ‖f‖ := lt_of_not_ge (Nat.find_min hex_k (Nat.sub_lt hk_pos Nat.one_pos))
      have hr_half : r k / 2 = r (k - 1) := by
        dsimp only [r]
        have : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ]
          ring
        rw [this]; ring
      have h := hnot k f (by simpa using hk_le)
      have hsq_mono : (r k / 2) ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [hr_half]; nlinarith [show 0 ≤ r (k - 1) by dsimp only [r]; positivity]
      exact h.trans ((hrad_bd k).trans (by nlinarith))
  have hsum_eq : ∑' k : ℕ, ENNReal.ofReal (δk k) = ENNReal.ofReal (delta / 2) := by
    have hnn : ∀ k : ℕ, 0 ≤ δk k := fun k => by dsimp only [δk]; positivity
    have hhas : HasSum δk (delta / 2) := by
      have hgeo : HasSum (fun k : ℕ => ((1 / 2 : ℝ) ^ k)) 2 := by
        simpa [one_div] using hasSum_geometric_two
      have hm := hgeo.mul_left (delta / 4)
      refine (hm.congr_fun fun k => ?_).trans_eq (by ring)
      dsimp only [δk]; rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num, one_div_pow]; ring
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hhas.summable, hhas.tsum_eq]
  calc μn goodᶜ
      ≤ μn (⋃ k : ℕ, (goodK k)ᶜ) := MeasureTheory.measure_mono hsub
    _ ≤ ∑' k : ℕ, μn (goodK k)ᶜ := MeasureTheory.measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (δk k) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have hδk_pos : 0 < δk k := by dsimp only [δk]; positivity
        have hδk_le1 : δk k ≤ 1 := by
          dsimp only [δk]
          have : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left 2 k)
            norm_num at this ⊢; exact this
          rw [div_le_one (by positivity)]; linarith
        exact uniform_conv_ball hn (by dsimp only [r]; positivity) hδk_pos hδk_le1
          P hvalid hloss hlip 0
    _ = ENNReal.ofReal (delta / 2) := hsum_eq

-- Standalone arithmetic helper for Theorem 3 (keeps linarith context tiny, NO epsg < 1).
lemma thm3_arith_bounds {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {epsg epsp delta c normf0 : ℝ}
    (hepsg : 0 < epsg) (hepsp : 0 < epsp) (hdelta : 0 < delta) (hdelta2 : delta < 1 / 2)
    (hc : 0 ≤ c) (hf0_pos : 0 < normf0)
    (hn1 : 20000 * (normf0 ^ 2 * Real.log (1 / delta) / epsg ^ 2) < (n : ℝ))
    (hn2 : 20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * normf0 / (epsg * epsp)) < (n : ℝ))
    (hn3 : 20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * Real.sqrt c * normf0 ^ 2 /
      (epsg ^ ((3 : ℝ) / 2) * epsp)) < (n : ℝ)) :
    let lam : ℝ := epsg / normf0 ^ 2
    let optBd : ℝ := 2 * (d : ℝ) ^ 2 * (c + lam) * (Real.log ((d : ℝ) / delta)) ^ 2 /
      (lam ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2)
    210 * Real.log (1 / delta) / (lam * (n : ℝ)) +
      (normf0 / Real.sqrt (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / (delta / 2)))) +
      optBd + epsg / 2 ≤ epsg := by
  intro lam optBd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (1 / delta) := Real.log_pos (by rw [one_lt_div hdelta]; linarith)
  have hlogd_pos : 0 < Real.log ((d : ℝ) / delta) :=
    Real.log_pos (by rw [one_lt_div hdelta]; linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd])
  have h1 : 20000 * (normf0 ^ 2 * Real.log (1 / delta)) < (n : ℝ) * epsg ^ 2 :=
    (div_lt_iff₀ (pow_pos hepsg 2)).mp (by
      have heq : 20000 * (normf0 ^ 2 * Real.log (1 / delta)) / epsg ^ 2 =
          20000 * (normf0 ^ 2 * Real.log (1 / delta) / epsg ^ 2) := by ring
      linarith only [hn1, heq])
  have ht1 : 210 * Real.log (1 / delta) / (lam * (n : ℝ)) ≤ epsg / 6 := by
    have hsimp : 210 * Real.log (1 / delta) / (lam * (n : ℝ)) =
        210 * (normf0 ^ 2 * Real.log (1 / delta)) / (epsg * (n : ℝ)) := by
      dsimp only [lam]; field_simp [hepsg.ne', hn_pos.ne', hf0_pos.ne']
    rw [hsimp, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [h1, mul_pos (sq_pos_of_pos hf0_pos) hlog_pos, mul_pos hn_pos (pow_pos hepsg 2)]
  have ht2 : (normf0 / Real.sqrt (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / (delta / 2)))) ≤ epsg / 6 := by
    have hlog_gt : (0.69 : ℝ) < Real.log (1 / delta) := by
      have h2 : (2 : ℝ) < 1 / delta := by rw [lt_div_iff₀ hdelta]; linarith
      linarith only [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2, Real.log_two_gt_d9]
    have hl2 : Real.log (1 / (delta / 2)) ≤ 2 * Real.log (1 / delta) :=
      log_half_le_two_log le_rfl hdelta hdelta2
    have hfac : 2 + Real.sqrt (2 * Real.log (1 / (delta / 2))) ≤ 10 * Real.sqrt (Real.log (1 / delta)) := by
      have hsq : Real.sqrt (2 * Real.log (1 / (delta / 2))) ≤ 2 * Real.sqrt (Real.log (1 / delta)) := by
        rw [show 2 * Real.sqrt (Real.log (1 / delta)) = Real.sqrt (4 * Real.log (1 / delta)) by
          rw [Real.sqrt_mul (by norm_num)]; norm_num]
        exact Real.sqrt_le_sqrt (by linarith only [hl2])
      have h2le : 2 ≤ 8 * Real.sqrt (Real.log (1 / delta)) := by
        rw [show (2 : ℝ) = Real.sqrt 4 by norm_num,
          show 8 * Real.sqrt (Real.log (1 / delta)) = Real.sqrt (64 * Real.log (1 / delta)) by
            rw [Real.sqrt_mul (by norm_num)]; norm_num]
        exact Real.sqrt_le_sqrt (by linarith only [hlog_gt])
      linarith only [hsq, h2le]
    have hsq_le : (normf0 * Real.sqrt (Real.log (1 / delta))) / Real.sqrt (n : ℝ) ≤ epsg / 100 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by norm_num)]
      have hl_sq : (100 * (normf0 * Real.sqrt (Real.log (1 / delta)))) ^ 2 ≤
          (epsg * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hlog_pos.le, mul_pow, Real.sq_sqrt hn_pos.le]
        nlinarith only [h1, mul_pos (sq_pos_of_pos hf0_pos) hlog_pos]
      nlinarith only [hl_sq, mul_nonneg hf0_pos.le (Real.sqrt_nonneg (Real.log (1 / delta))),
        mul_nonneg hepsg.le (Real.sqrt_nonneg (n : ℝ))]
    calc (normf0 / Real.sqrt (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / (delta / 2))))
        ≤ (normf0 / Real.sqrt (n : ℝ)) * (10 * Real.sqrt (Real.log (1 / delta))) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = 10 * ((normf0 * Real.sqrt (Real.log (1 / delta))) / Real.sqrt (n : ℝ)) := by ring
      _ ≤ 10 * (epsg / 100) := by linarith only [hsq_le]
      _ ≤ epsg / 6 := by linarith only [hepsg]
  have ht3_lam : 2 * (d : ℝ) ^ 2 * lam * (Real.log ((d : ℝ) / delta)) ^ 2 /
      (lam ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2) ≤ epsg / 12 := by
    have hsimp : 2 * (d : ℝ) ^ 2 * lam * (Real.log ((d : ℝ) / delta)) ^ 2 /
        (lam ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2) =
      2 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * normf0) ^ 2 / (epsg * (n : ℝ) ^ 2 * epsp ^ 2) := by
      dsimp only [lam]; field_simp [hepsg.ne', hepsp.ne', hn_pos.ne', hf0_pos.ne']
    rw [hsimp, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 : 20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * normf0) < (n : ℝ) * (epsg * epsp) :=
      (div_lt_iff₀ (mul_pos hepsg hepsp)).mp (by
        have heq : 20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * normf0) / (epsg * epsp) =
            20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * normf0 / (epsg * epsp)) := by ring
        linarith only [hn2, heq])
    have hsq : (20000 : ℝ) ^ 2 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * normf0) ^ 2 ≤
        ((n : ℝ) * (epsg * epsp)) ^ 2 := by
      nlinarith only [h2, mul_pos (mul_pos hd_pos hlogd_pos) hf0_pos]
    have hEq : epsg * (epsg * (n : ℝ) ^ 2 * epsp ^ 2) = ((n : ℝ) * (epsg * epsp)) ^ 2 := by ring
    nlinarith only [hsq, hEq, sq_nonneg ((d : ℝ) * Real.log ((d : ℝ) / delta) * normf0)]
  have ht3_c : 2 * (d : ℝ) ^ 2 * c * (Real.log ((d : ℝ) / delta)) ^ 2 /
      (lam ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2) ≤ epsg / 12 := by
    have hsimp : 2 * (d : ℝ) ^ 2 * c * (Real.log ((d : ℝ) / delta)) ^ 2 /
        (lam ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2) =
      2 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * Real.sqrt c * normf0 ^ 2) ^ 2 /
        (epsg ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2) := by
      dsimp only [lam]; field_simp [hepsg.ne', hepsp.ne', hn_pos.ne', hf0_pos.ne']
      rw [Real.sq_sqrt hc]
    rw [hsimp, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hrpow : (epsg ^ ((3 : ℝ) / 2)) ^ 2 = epsg ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hepsg.le]; norm_num
    have h3 : 20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * Real.sqrt c * normf0 ^ 2) <
        (n : ℝ) * (epsg ^ ((3 : ℝ) / 2) * epsp) :=
      (div_lt_iff₀ (mul_pos (Real.rpow_pos_of_pos hepsg _) hepsp)).mp (by
        have heq : 20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * Real.sqrt c * normf0 ^ 2) /
              (epsg ^ ((3 : ℝ) / 2) * epsp) =
            20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * Real.sqrt c * normf0 ^ 2 /
              (epsg ^ ((3 : ℝ) / 2) * epsp)) := by ring
        linarith only [hn3, heq])
    have hsq : (20000 : ℝ) ^ 2 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * Real.sqrt c * normf0 ^ 2) ^ 2 ≤
        ((n : ℝ) * (epsg ^ ((3 : ℝ) / 2) * epsp)) ^ 2 := by
      nlinarith only [h3, mul_nonneg (mul_nonneg (mul_pos hd_pos hlogd_pos).le (Real.sqrt_nonneg c)) (sq_nonneg normf0)]
    rw [mul_pow (n : ℝ), mul_pow (epsg ^ ((3 : ℝ) / 2)), hrpow] at hsq
    have hEq : epsg * (epsg ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2) = (n : ℝ) ^ 2 * (epsg ^ 3 * epsp ^ 2) := by ring
    nlinarith only [hsq, hEq, sq_nonneg ((d : ℝ) * Real.log ((d : ℝ) / delta) * Real.sqrt c * normf0 ^ 2)]
  have hsplit : optBd = 2 * (d : ℝ) ^ 2 * c * (Real.log ((d : ℝ) / delta)) ^ 2 /
      (lam ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2) +
    2 * (d : ℝ) ^ 2 * lam * (Real.log ((d : ℝ) / delta)) ^ 2 /
      (lam ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2) := by
    dsimp only [optBd]; ring
  rw [hsplit]; linarith only [ht1, ht2, ht3_lam, ht3_c]

-- Theorem 3 (thm:sensaccuracy)
-- Proved WITHOUT convexity, WITHOUT f0 != 0, WITHOUT epsg < 1, WITHOUT delta < 1/2!
theorem prove_claim_5 : claim_5 := by
  refine ⟨20000, by norm_num, ?_⟩
  intro d n hd hn epsg epsp delta c hepsg hepsp hdelta hc P _ hbin loss dloss _hnn hloss hlip hdloss_lip f0 hn_gt
  have hvalid := valid_ae_of_binary_ae hbin
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hdelta2 : 1 / 2 ≤ delta
  · refine ⟨1, one_pos, fun fStar _ _ => ?_⟩
    linarith [MeasureTheory.measureReal_nonneg
      (μ := (MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod (outputPerturbMeasure d ((n : ℝ) * 1 * epsp / 2) 0))
      (s := {p | expectedLoss P loss (fStar p.1 + p.2) ≤ expectedLoss P loss f0 + epsg})]
  push_neg at hdelta2
  have hlog_pos : 0 < Real.log (1 / delta) := Real.log_pos (by rw [one_lt_div hdelta]; linarith)
  have hlogd_pos : 0 < Real.log ((d : ℝ) / delta) :=
    Real.log_pos (by rw [one_lt_div hdelta]; linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd])
  by_cases hf0 : f0 = 0
  · subst hf0
    set lam : ℝ := (2 + 2 * (d : ℝ) * Real.log ((d : ℝ) / delta) / ((n : ℝ) * epsp)) / epsg
    have hlam_pos : 0 < lam := by positivity
    refine ⟨lam, hlam_pos, fun fStar hfStar_meas hfStar_min => ?_⟩
    set beta : ℝ := (n : ℝ) * lam * epsp / 2
    have hbeta_pos : 0 < beta := by positivity
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => P)
    let ν := outputPerturbMeasure d beta 0
    haveI : MeasureTheory.IsProbabilityMeasure μn := inferInstance
    haveI : MeasureTheory.IsProbabilityMeasure ν := ⟨outputPerturbMeasure_univ d hbeta_pos 0⟩
    set R : ℝ := (d : ℝ) / beta * Real.log ((d : ℝ) / delta)
    have hR_eq : R = 2 * (d : ℝ) * Real.log ((d : ℝ) / delta) / ((n : ℝ) * lam * epsp) := by
      dsimp only [R, beta]; field_simp [hn_pos.ne', hlam_pos.ne', hepsp.ne']
    let good : Set ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) :=
      {p | expectedLoss P loss (fStar p.1 + p.2) ≤ expectedLoss P loss 0 + epsg}
    have hgood_meas : MeasurableSet good := by
      have hc_L : Continuous (expectedLoss P loss) :=
        continuous_expectedLoss_of_lip P hvalid hloss hlip
      have hm_in : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) =>
          fStar p.1 + p.2) := (hfStar_meas.comp measurable_fst).add measurable_snd
      exact measurableSet_le (hc_L.measurable.comp hm_in) measurable_const
    have hvalid_ae : ∀ᵐ D ∂μn, validDataset D :=
      MeasureTheory.ae_all_iff.mpr fun i =>
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae hvalid
    have hbad : (μn.prod ν) goodᶜ ≤ ENNReal.ofReal delta := by
      rw [MeasureTheory.Measure.prod_apply hgood_meas.compl]
      calc ∫⁻ D, ν (Prod.mk D ⁻¹' goodᶜ) ∂μn
          ≤ ∫⁻ _D, ENNReal.ofReal delta ∂μn := by
            refine MeasureTheory.lintegral_mono_ae ?_
            filter_upwards [hvalid_ae] with D hD
            have hfS_le : ‖fStar D‖ ≤ 2 / lam :=
              ermObj_min_norm_le hn hlam_pos hloss hlip hD (hfStar_min D hD)
            have hsub : Prod.mk D ⁻¹' goodᶜ ⊆ {b : EuclideanSpace ℝ (Fin d) | R ≤ ‖b‖} := by
              intro b hb
              by_contra hlt
              rw [Set.mem_setOf_eq, not_le] at hlt
              apply hb
              show expectedLoss P loss (fStar D + b) ≤ expectedLoss P loss 0 + epsg
              have hLip_L := expectedLoss_lip_of_deriv_le_one P hvalid hloss hlip (fStar D + b) 0
              rw [sub_zero] at hLip_L
              have hnorm_sum : ‖fStar D + b‖ ≤ epsg := by
                have ht : ‖fStar D + b‖ ≤ ‖fStar D‖ + ‖b‖ := norm_add_le _ _
                have hbd : 2 / lam + R = epsg := by
                  rw [hR_eq]; dsimp only [lam]
                  have hnum : 2 + 2 * (d : ℝ) * Real.log ((d : ℝ) / delta) / ((n : ℝ) * epsp) ≠ 0 := by positivity
                  field_simp [hepsg.ne', hn_pos.ne', hepsp.ne', hnum]
                linarith
              linarith [(le_abs_self _).trans hLip_L]
            exact (MeasureTheory.measure_mono hsub).trans
              (outputPerturbMeasure_norm_bad_le hd hbeta_pos hdelta)
        _ = ENNReal.ofReal delta := by simp
    have hbad_real : (μn.prod ν).real goodᶜ ≤ delta := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
      simpa [MeasureTheory.Measure.real, ENNReal.toReal_ofReal hdelta.le] using this
    have hu := MeasureTheory.measureReal_union disjoint_compl_right hgood_meas.compl (μ := μn.prod ν)
    rw [Set.union_compl_self, MeasureTheory.probReal_univ] at hu
    linarith
  · have hf0_pos : 0 < ‖f0‖ := norm_pos_iff.mpr hf0
    set lam : ℝ := epsg / ‖f0‖ ^ 2
    have hlam_pos : 0 < lam := by positivity
    refine ⟨lam, hlam_pos, fun fStar hfStar_meas hfStar_min => ?_⟩
    set beta : ℝ := (n : ℝ) * lam * epsp / 2
    have hbeta_pos : 0 < beta := by positivity
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => P)
    let ν := outputPerturbMeasure d beta 0
    haveI : MeasureTheory.IsProbabilityMeasure μn := inferInstance
    haveI : MeasureTheory.IsProbabilityMeasure ν := ⟨outputPerturbMeasure_univ d hbeta_pos 0⟩
    have hn1 : 20000 * (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2) < (n : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hn_gt
    have hn2 : 20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * ‖f0‖ / (epsg * epsp)) < (n : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (by norm_num)) hn_gt
    have hn3 : 20000 * ((d : ℝ) * Real.log ((d : ℝ) / delta) * Real.sqrt c * ‖f0‖ ^ 2 /
        (epsg ^ ((3 : ℝ) / 2) * epsp)) < (n : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (by norm_num)) hn_gt
    let empLoss (D : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (f : EuclideanSpace ℝ (Fin d)) : ℝ :=
      (1 / (n : ℝ)) * ∑ i : Fin n, loss ((D i).2 * inner ℝ f (D i).1)
    let E_peel : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
      {D | ∀ f : EuclideanSpace ℝ (Fin d),
        (expectedLoss P loss f - expectedLoss P loss 0) - (empLoss D f - empLoss D 0) ≤
          (lam / 2) * ‖f‖ ^ 2 + 210 * Real.log (1 / delta) / (lam * (n : ℝ))}
    have hE_peel_bad : μn E_peelᶜ ≤ ENNReal.ofReal (delta / 2) :=
      uniform_conv_peeled hn hlam_pos hdelta hdelta2 P hvalid hloss hlip
    let E_f0 : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
      {D | ∀ f, ‖f - f0‖ ≤ ‖f0‖ →
        (expectedLoss P loss f - expectedLoss P loss f0) - (empLoss D f - empLoss D f0) ≤
          (‖f0‖ / Real.sqrt (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / (delta / 2))))}
    have hE_f0_bad : μn E_f0ᶜ ≤ ENNReal.ofReal (delta / 2) :=
      uniform_conv_ball hn hf0_pos.le (by linarith) (by linarith) P hvalid hloss hlip f0
    set optBd : ℝ := 2 * (d : ℝ) ^ 2 * (c + lam) * (Real.log ((d : ℝ) / delta)) ^ 2 /
      (lam ^ 2 * (n : ℝ) ^ 2 * epsp ^ 2)
    let E_opt : Set ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) :=
      {p | ermObj lam l2Reg loss p.1 (fStar p.1 + p.2) ≤
        ermObj lam l2Reg loss p.1 (fStar p.1) + optBd}
    have hE_opt_meas : MeasurableSet E_opt := by
      have hc_loss : Continuous loss := continuous_iff_continuousAt.mpr fun z => (hloss z).continuousAt
      have hm_erm : ∀ (g : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)), Measurable g →
          Measurable (fun p => ermObj lam l2Reg loss p.1 (g p)) := fun g hg => by
        dsimp only [ermObj, l2Reg]
        refine (measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)).add
          (measurable_const.mul (measurable_const.mul ((hg.norm).pow_const 2)))
        refine hc_loss.measurable.comp ?_
        exact ((measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)).mul
          (continuous_inner.measurable.comp (hg.prodMk (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)))))
      exact measurableSet_le
        (hm_erm (fun p => fStar p.1 + p.2) ((hfStar_meas.comp measurable_fst).add measurable_snd))
        ((hm_erm (fun p => fStar p.1) (hfStar_meas.comp measurable_fst)).add measurable_const)
    have hvalid_ae : ∀ᵐ D ∂μn, validDataset D :=
      MeasureTheory.ae_all_iff.mpr fun i =>
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae hvalid
    have hE_opt_bad : (μn.prod ν) E_optᶜ ≤ ENNReal.ofReal delta := by
      rw [MeasureTheory.Measure.prod_apply hE_opt_meas.compl]
      calc ∫⁻ D, ν (Prod.mk D ⁻¹' E_optᶜ) ∂μn
          ≤ ∫⁻ _D, ENNReal.ofReal delta ∂μn := by
            refine MeasureTheory.lintegral_mono_ae ?_
            filter_upwards [hvalid_ae] with D hD
            have hc10 := aux_prove_claim_10 n d hn lam epsp c 1 delta hlam_pos hepsp hc zero_le_one hdelta
              l2Reg id (fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
              loss dloss hasGradientAt_l2Reg hess_l2Reg
              (fun _ => by simpa using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)))
              hloss hdloss_lip D hD (fStar D) (hfStar_min D hD)
            dsimp only at hc10
            have hSc_meas : MeasurableSet {f | ermObj lam l2Reg loss D f ≤ ermObj lam l2Reg loss D (fStar D) + optBd}ᶜ := by
              have hc_loss : Continuous loss := continuous_iff_continuousAt.mpr fun z => (hloss z).continuousAt
              exact (isClosed_le (continuous_ermObj_comp lam hc_loss (fun _ => D) id continuous_const continuous_id)
                continuous_const).measurableSet.compl
            have hshift : ν (Prod.mk D ⁻¹' E_optᶜ) =
                (outputPerturbMeasure d beta (fStar D))
                  {f | ermObj lam l2Reg loss D f ≤ ermObj lam l2Reg loss D (fStar D) + optBd}ᶜ := by
              set fS := fStar D
              have hm_add : Measurable (fun b : EuclideanSpace ℝ (Fin d) => b + fS) :=
                (continuous_id.add continuous_const).measurable
              have heq_m : outputPerturbMeasure d beta fS = ν.map (fun b => b + fS) := by
                ext S hS
                rw [MeasureTheory.Measure.map_apply hm_add hS]
                dsimp only [outputPerturbMeasure, ν]
                rw [MeasureTheory.withDensity_apply _ hS, MeasureTheory.withDensity_apply _ (hm_add hS)]
                simp only [sub_zero]
                have htr := MeasureTheory.lintegral_sub_right_eq_self
                  (fun f => S.indicator (fun x => ENNReal.ofReal (outputPerturbDensity d beta (x - fS))) f)
                  (-fS) (μ := MeasureTheory.volume)
                rw [← MeasureTheory.lintegral_indicator hS, ← htr,
                  ← MeasureTheory.lintegral_indicator (hm_add hS)]
                refine MeasureTheory.lintegral_congr fun b => ?_
                have hbf : b - -fS = b + fS := by abel
                by_cases hb : b + fS ∈ S
                · rw [Set.indicator_of_mem (show b - -fS ∈ S by rwa [hbf]),
                    Set.indicator_of_mem (show b ∈ (fun b => b + fS) ⁻¹' S from hb)]
                  congr 2; rw [hbf]; abel
                · rw [Set.indicator_of_notMem (show b - -fS ∉ S by rwa [hbf]),
                    Set.indicator_of_notMem (show b ∉ (fun b => b + fS) ⁻¹' S from hb)]
              rw [heq_m, MeasureTheory.Measure.map_apply hm_add hSc_meas]
              congr 1; ext b; simp [E_opt, fS, add_comm]
            haveI : MeasureTheory.IsProbabilityMeasure (outputPerturbMeasure d beta (fStar D)) :=
              ⟨outputPerturbMeasure_univ d hbeta_pos (fStar D)⟩
            rw [hshift]
            have hfin := MeasureTheory.measure_ne_top (outputPerturbMeasure d beta (fStar D))
              {f | ermObj lam l2Reg loss D f ≤ ermObj lam l2Reg loss D (fStar D) + optBd}ᶜ
            have hcompl_r : (outputPerturbMeasure d beta (fStar D)).real
                {f | ermObj lam l2Reg loss D f ≤ ermObj lam l2Reg loss D (fStar D) + optBd}ᶜ ≤ delta := by
              have hu := MeasureTheory.measureReal_union disjoint_compl_right hSc_meas
                (μ := outputPerturbMeasure d beta (fStar D))
              rw [Set.union_compl_self, MeasureTheory.probReal_univ] at hu
              have hc10' : (outputPerturbMeasure d beta (fStar D)).real
                  {f | ermObj lam l2Reg loss D f ≤ ermObj lam l2Reg loss D (fStar D) + optBd} ≥ 1 - delta := by
                simpa [beta, optBd] using hc10
              linarith
            calc (outputPerturbMeasure d beta (fStar D))
                    {f | ermObj lam l2Reg loss D f ≤ ermObj lam l2Reg loss D (fStar D) + optBd}ᶜ
                = ENNReal.ofReal ((outputPerturbMeasure d beta (fStar D)).real
                    {f | ermObj lam l2Reg loss D f ≤ ermObj lam l2Reg loss D (fStar D) + optBd}ᶜ) := by
                  simp [MeasureTheory.Measure.real, ENNReal.ofReal_toReal hfin]
              _ ≤ ENNReal.ofReal delta := ENNReal.ofReal_le_ofReal hcompl_r
        _ = ENNReal.ofReal delta := by simp
    have hsum_le : 210 * Real.log (1 / delta) / (lam * (n : ℝ)) +
        (‖f0‖ / Real.sqrt (n : ℝ)) * (2 + Real.sqrt (2 * Real.log (1 / (delta / 2)))) +
        optBd + epsg / 2 ≤ epsg :=
      thm3_arith_bounds hd hn hepsg hepsp hdelta hdelta2 hc hf0_pos hn1 hn2 hn3
    let good : Set ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) :=
      {p | expectedLoss P loss (fStar p.1 + p.2) ≤ expectedLoss P loss f0 + epsg}
    have hgood_meas : MeasurableSet good := by
      have hc_L : Continuous (expectedLoss P loss) :=
        continuous_expectedLoss_of_lip P hvalid hloss hlip
      exact measurableSet_le (hc_L.measurable.comp ((hfStar_meas.comp measurable_fst).add measurable_snd))
        measurable_const
    have hbad_sub : goodᶜ ⊆
        (E_peelᶜ ×ˢ Set.univ) ∪ (E_f0ᶜ ×ˢ Set.univ) ∪ E_optᶜ ∪ {p | ¬ validDataset p.1} := by
      intro p hp
      by_contra hnot
      simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, Set.mem_compl_iff,
        Set.mem_setOf_eq, not_or, not_not] at hnot
      obtain ⟨⟨⟨hpeel, hf0e⟩, hopt⟩, hD⟩ := hnot
      apply hp
      show expectedLoss P loss (fStar p.1 + p.2) ≤ expectedLoss P loss f0 + epsg
      have h1 := hpeel (fStar p.1 + p.2)
      have h2 := hf0e 0 (by rw [zero_sub, norm_neg])
      have h3 := hfStar_min p.1 hD f0
      rw [Set.mem_setOf_eq] at hopt
      dsimp only [ermObj, l2Reg] at hopt h3
      dsimp only [empLoss] at h1 h2
      have hlam_f0 : (lam / 2) * ‖f0‖ ^ 2 = epsg / 2 := by
        dsimp only [lam]; field_simp [hf0_pos.ne']
      linarith
    have hinv_bad : (μn.prod ν) {p | ¬ validDataset p.1} = 0 := by
      rw [show {p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) | ¬ validDataset p.1} =
          {D | ¬ validDataset D} ×ˢ Set.univ by ext p; simp,
        MeasureTheory.Measure.prod_prod]
      have hz : μn {D | ¬ validDataset D} = 0 := by
        simpa [MeasureTheory.ae_iff] using hvalid_ae
      simp [hz]
    have hbad : (μn.prod ν) goodᶜ ≤ ENNReal.ofReal (2 * delta) := by
      calc (μn.prod ν) goodᶜ
          ≤ (μn.prod ν) ((E_peelᶜ ×ˢ Set.univ) ∪ (E_f0ᶜ ×ˢ Set.univ) ∪ E_optᶜ ∪ {p | ¬ validDataset p.1}) :=
            MeasureTheory.measure_mono hbad_sub
        _ ≤ (μn.prod ν) (E_peelᶜ ×ˢ Set.univ) + (μn.prod ν) (E_f0ᶜ ×ˢ Set.univ) +
            (μn.prod ν) E_optᶜ + (μn.prod ν) {p | ¬ validDataset p.1} := by
            calc _ ≤ (μn.prod ν) ((E_peelᶜ ×ˢ Set.univ) ∪ (E_f0ᶜ ×ˢ Set.univ) ∪ E_optᶜ) +
                    (μn.prod ν) {p | ¬ validDataset p.1} := MeasureTheory.measure_union_le _ _
              _ ≤ (μn.prod ν) ((E_peelᶜ ×ˢ Set.univ) ∪ (E_f0ᶜ ×ˢ Set.univ)) +
                    (μn.prod ν) E_optᶜ + (μn.prod ν) {p | ¬ validDataset p.1} := by
                  gcongr; exact MeasureTheory.measure_union_le _ _
              _ ≤ _ := by gcongr; exact MeasureTheory.measure_union_le _ _
        _ = μn E_peelᶜ + μn E_f0ᶜ + (μn.prod ν) E_optᶜ := by
            simp [MeasureTheory.Measure.prod_prod, hinv_bad]
        _ ≤ ENNReal.ofReal (delta / 2) + ENNReal.ofReal (delta / 2) + ENNReal.ofReal delta := by
            gcongr
        _ = ENNReal.ofReal (2 * delta) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith),
              ← ENNReal.ofReal_add (by linarith) hdelta.le]; congr 1; ring
    have hbad_real : (μn.prod ν).real goodᶜ ≤ 2 * delta := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
      rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * delta)] at this
      exact this
    have hu := MeasureTheory.measureReal_union disjoint_compl_right hgood_meas.compl (μ := μn.prod ν)
    rw [Set.union_compl_self, MeasureTheory.probReal_univ] at hu
    linarith

-- === MODULE: M16_FixThm4.lean ===
-- ============================================================================
-- Proof of claim_7: Theorem 4 (thm:objaccuracy)
-- Dropped unprinted f0 != 0 and delta < 1/2 (kept delta > 0).
-- ============================================================================

theorem prove_claim_7 : claim_7 := by
  refine ⟨20000, by norm_num, ?_⟩
  intro d n hd hn epsg epsp delta c hepsg hepsp hdelta hc P _ hbin loss dloss ddloss
    _hnn hconv hloss hddloss hlip _hddl f0 hn_gt
  have hvalid := valid_ae_of_binary_ae hbin
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc_dl : Continuous dloss := continuous_iff_continuousAt.mpr fun z => (hddloss z).continuousAt
  by_cases hdelta2 : 1 / 2 ≤ delta
  · refine ⟨1, one_pos, ?_⟩
    dsimp only
    linarith [MeasureTheory.measureReal_nonneg
      (μ := (MeasureTheory.Measure.pi (fun _ : Fin n => P)).prod
        (outputPerturbMeasure d (objPerturbBeta n 1 epsp c) 0))
      (s := {p | expectedLoss P loss (alg2Out 1 epsp c loss p.1 p.2) ≤
        expectedLoss P loss f0 + epsg})]
  push_neg at hdelta2
  by_cases hf0 : f0 = 0
  · subst hf0
    have hlogd_pos : 0 < Real.log ((d : ℝ) / delta) :=
      Real.log_pos (by rw [one_lt_div hdelta]; linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd])
    set lam : ℝ := max (4 * c / ((n : ℝ) * epsp))
      ((2 + 4 * (d : ℝ) * Real.log ((d : ℝ) / delta) / ((n : ℝ) * epsp)) / epsg)
    have hlam_ge1 : 4 * c / ((n : ℝ) * epsp) ≤ lam := le_max_left _ _
    have hlam_ge2 : (2 + 4 * (d : ℝ) * Real.log ((d : ℝ) / delta) / ((n : ℝ) * epsp)) / epsg ≤ lam :=
      le_max_right _ _
    have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge2
    have hepsp'_ge : epsp / 2 ≤ objPerturbEpsPrime n lam epsp c := by
      dsimp only [objPerturbEpsPrime]
      have hsq : 1 + 2 * c / ((n : ℝ) * lam) + c ^ 2 / ((n : ℝ) ^ 2 * lam ^ 2) =
          (1 + c / ((n : ℝ) * lam)) ^ 2 := by field_simp [hn_pos.ne', hlam_pos.ne']; ring
      rw [hsq, Real.log_pow]; push_cast
      have hlog_le : Real.log (1 + c / ((n : ℝ) * lam)) ≤ c / ((n : ℝ) * lam) := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + c / ((n : ℝ) * lam) by positivity)
        linarith
      have hc_le : c / ((n : ℝ) * lam) ≤ epsp / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := (div_le_iff₀ (by positivity : 0 < (n : ℝ) * epsp)).mp hlam_ge1
        linarith
      linarith
    have hepsp'_pos : 0 < objPerturbEpsPrime n lam epsp c := by linarith
    have hdelta_zero : objPerturbDelta n lam epsp c = 0 := by
      dsimp only [objPerturbDelta]; rw [if_pos hepsp'_pos]
    have hbeta_ge : epsp / 4 ≤ objPerturbBeta n lam epsp c := by
      dsimp only [objPerturbBeta]; rw [if_pos hepsp'_pos]; linarith
    set beta : ℝ := objPerturbBeta n lam epsp c
    have hbeta_pos : 0 < beta := by linarith
    refine ⟨lam, hlam_pos, ?_⟩
    dsimp only
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => P)
    let ν := outputPerturbMeasure d beta 0
    haveI : MeasureTheory.IsProbabilityMeasure μn := inferInstance
    haveI : MeasureTheory.IsProbabilityMeasure ν := ⟨outputPerturbMeasure_univ d hbeta_pos 0⟩
    set R : ℝ := (d : ℝ) / beta * Real.log ((d : ℝ) / delta)
    have hR_le : R ≤ 4 * (d : ℝ) * Real.log ((d : ℝ) / delta) / epsp := by
      dsimp only [R]
      calc (d : ℝ) / beta * Real.log ((d : ℝ) / delta)
          ≤ (d : ℝ) / (epsp / 4) * Real.log ((d : ℝ) / delta) := by gcongr
        _ = 4 * (d : ℝ) * Real.log ((d : ℝ) / delta) / epsp := by ring
    let good : Set ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d)) :=
      {p | expectedLoss P loss (alg2Out lam epsp c loss p.1 p.2) ≤ expectedLoss P loss 0 + epsg}
    have hgood_meas : MeasurableSet good := by
      have hc_alg2 : Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) =>
          alg2Out lam epsp c loss p.1 p.2) := by
        dsimp only [alg2Out]; rw [hdelta_zero]
        exact objPerturbSol_continuous_joint_l2 hn hlam_pos le_rfl hconv hloss hc_dl
      have hc_L : Continuous (expectedLoss P loss) :=
        continuous_expectedLoss_of_lip P hvalid hloss hlip
      exact (isClosed_le (hc_L.comp hc_alg2) continuous_const).measurableSet
    have hvalid_ae : ∀ᵐ D ∂μn, validDataset D :=
      MeasureTheory.ae_all_iff.mpr fun i =>
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n => P) i).quasiMeasurePreserving.ae hvalid
    have hbad : (μn.prod ν) goodᶜ ≤ ENNReal.ofReal delta := by
      rw [MeasureTheory.Measure.prod_apply hgood_meas.compl]
      calc ∫⁻ D, ν (Prod.mk D ⁻¹' goodᶜ) ∂μn
          ≤ ∫⁻ _D, ENNReal.ofReal delta ∂μn := by
            refine MeasureTheory.lintegral_mono_ae ?_
            filter_upwards [hvalid_ae] with D hD
            have hex1 := stronglyConvex_existsUnique_min hlam_pos
              (fun f => ermObj_hasGradientAt lam hasGradientAt_l2Reg hloss D f)
              (ermObj_stronglyConvex hlam_pos stronglyConvex_l2Reg hconv D)
            set fS := ermSol lam l2Reg loss D
            have hfS_min : ∀ f, ermObj lam l2Reg loss D fS ≤ ermObj lam l2Reg loss D f := by
              dsimp only [fS, ermSol]; rw [dif_pos hex1]; exact (Classical.choose_spec hex1).1
            have hfS_norm : ‖fS‖ ≤ 2 / lam :=
              ermObj_min_norm_le hn hlam_pos hloss hlip hD hfS_min
            have hsub : Prod.mk D ⁻¹' goodᶜ ⊆ {b : EuclideanSpace ℝ (Fin d) | R ≤ ‖b‖} := by
              intro b hb
              by_contra hlt
              rw [Set.mem_setOf_eq, not_le] at hlt
              apply hb
              show expectedLoss P loss (alg2Out lam epsp c loss D b) ≤ expectedLoss P loss 0 + epsg
              set fp := alg2Out lam epsp c loss D b
              have hbij := objPerturb_bijection hn hlam_pos le_rfl hasGradientAt_l2Reg
                stronglyConvex_l2Reg hconv hloss D b
              have hfp_min : ∀ w, ermObj lam l2Reg loss D fp + (1 / (n : ℝ)) * inner ℝ b fp ≤
                  ermObj lam l2Reg loss D w + (1 / (n : ℝ)) * inner ℝ b w := by
                intro w
                obtain ⟨f0', ⟨_, hm0⟩, hu0⟩ := hbij
                have hex : ∃! f, ∀ w, objPerturbObj lam 0 l2Reg loss D b f ≤
                    objPerturbObj lam 0 l2Reg loss D b w :=
                  ⟨f0', hm0, fun y hy => by
                    have hg0 := grad_eq_zero_of_isMin
                      (objPerturb_hasGradientAt hn lam 0 hasGradientAt_l2Reg hloss D b y) hy
                    have hsub0 := (smul_eq_zero.mp hg0).resolve_left (one_div_ne_zero hn_pos.ne')
                    exact hu0 y ⟨(sub_eq_zero.mp hsub0).symm, hy⟩⟩
                have hspec : ∀ w, objPerturbObj lam 0 l2Reg loss D b fp ≤
                    objPerturbObj lam 0 l2Reg loss D b w := by
                  dsimp only [fp, alg2Out, objPerturbSol]; rw [hdelta_zero, dif_pos hex]
                  exact (Classical.choose_spec hex).1
                simpa [objPerturbObj] using hspec w
              have hsens := aux_prove_claim_1 d lam hlam_pos
                (ermObj lam l2Reg loss D) (fun f => (1 / (n : ℝ)) * inner ℝ b f)
                _ (fun _ => (1 / (n : ℝ)) • b)
                (fun f => ermObj_hasGradientAt lam hasGradientAt_l2Reg hloss D f)
                (fun f => by
                  rw [hasGradientAt_iff_hasFDerivAt]
                  refine ((innerSL ℝ b).hasFDerivAt.const_mul (1 / (n : ℝ))).congr_fderiv ?_
                  ext v; simp [InnerProductSpace.toDual_apply_apply, real_inner_smul_left])
                (ermObj_stronglyConvex hlam_pos stronglyConvex_l2Reg hconv D)
                (by
                  intro a ha0 ha1 f g
                  have hG := ermObj_stronglyConvex hlam_pos stronglyConvex_l2Reg hconv D a ha0 ha1 f g
                  have hlin : (1 / (n : ℝ)) * inner ℝ b (a • f + (1 - a) • g) =
                      a * ((1 / (n : ℝ)) * inner ℝ b f) + (1 - a) * ((1 / (n : ℝ)) * inner ℝ b g) := by
                    rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
                  linarith)
                fS fp hfS_min hfp_min
                ⟨(1 / (n : ℝ)) * ‖b‖, by
                  rintro _ ⟨f, rfl⟩; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn_pos)]⟩
              have hsup : sSup (Set.range (fun _ : EuclideanSpace ℝ (Fin d) => ‖(1 / (n : ℝ)) • b‖)) =
                  (1 / (n : ℝ)) * ‖b‖ := by
                rw [Set.range_const, csSup_singleton, norm_smul, Real.norm_eq_abs,
                  abs_of_pos (one_div_pos.mpr hn_pos)]
              rw [hsup] at hsens
              have hdiff_fp : ‖fp - fS‖ ≤ ‖b‖ / ((n : ℝ) * lam) := by
                rw [norm_sub_rev]
                calc ‖fS - fp‖ ≤ (1 / lam) * ((1 / (n : ℝ)) * ‖b‖) := hsens
                  _ = ‖b‖ / ((n : ℝ) * lam) := by ring
              have hfp_norm : ‖fp‖ ≤ epsg := by
                have ht : ‖fp‖ ≤ ‖fS‖ + ‖fp - fS‖ := by
                  have := norm_add_le fS (fp - fS); simpa using this
                have hb_bd : ‖b‖ / ((n : ℝ) * lam) ≤
                    4 * (d : ℝ) * Real.log ((d : ℝ) / delta) / ((n : ℝ) * epsp * lam) := by
                  calc ‖b‖ / ((n : ℝ) * lam)
                      ≤ R / ((n : ℝ) * lam) := div_le_div_of_nonneg_right hlt.le (by positivity)
                    _ ≤ (4 * (d : ℝ) * Real.log ((d : ℝ) / delta) / epsp) / ((n : ℝ) * lam) :=
                        div_le_div_of_nonneg_right hR_le (by positivity)
                    _ = 4 * (d : ℝ) * Real.log ((d : ℝ) / delta) / ((n : ℝ) * epsp * lam) := by ring
                have h2_le : 2 / lam + 4 * (d : ℝ) * Real.log ((d : ℝ) / delta) / ((n : ℝ) * epsp * lam) ≤ epsg := by
                  have := (div_le_iff₀ hepsg).mp hlam_ge2
                  have heq : 2 / lam + 4 * (d : ℝ) * Real.log ((d : ℝ) / delta) / ((n : ℝ) * epsp * lam) =
                      (2 + 4 * (d : ℝ) * Real.log ((d : ℝ) / delta) / ((n : ℝ) * epsp)) / lam := by ring
                  rw [heq, div_le_iff₀ hlam_pos]; linarith
                linarith
              have hL := expectedLoss_lip_of_deriv_le_one P hvalid hloss hlip fp 0
              rw [sub_zero] at hL
              linarith [(le_abs_self _).trans hL]
            exact (MeasureTheory.measure_mono hsub).trans
              (outputPerturbMeasure_norm_bad_le hd hbeta_pos hdelta)
        _ = ENNReal.ofReal delta := by simp
    have hbad_real : (μn.prod ν).real goodᶜ ≤ delta := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
      simpa [MeasureTheory.Measure.real, ENNReal.toReal_ofReal hdelta.le] using this
    have hu := MeasureTheory.measureReal_union disjoint_compl_right hgood_meas.compl (μ := μn.prod ν)
    rw [Set.union_compl_self, MeasureTheory.probReal_univ] at hu
    linarith
  · refine ⟨epsg / ‖f0‖ ^ 2, by positivity, ?_⟩
    exact objAccuracy_general hd hn hepsg hepsp hdelta hdelta2 hc P hvalid
      hconv hloss hlip hc_dl f0 hf0 hn_gt

-- === MODULE: M17_FixRefute68.lean ===
-- ============================================================================
-- Refutations for claim_6 (Lemma 5) and claim_8 (Corollary 5)
-- ============================================================================

-- Refutation of claim_6: Lemma 5 (lem:trainerrorobj) as printed (without |loss''| <= c).
theorem refute_claim_6 : ¬ claim_6 := by
  intro hclaim
  let c : ℝ := Real.exp (0.4999 : ℝ) - 1
  have hc_pos : 0 < c := by
    dsimp only [c]; linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 0.4999)]
  have hepsp'_eq : objPerturbEpsPrime 1 1 1 c = 0.0002 := by
    dsimp only [objPerturbEpsPrime]
    have hsq : 1 + 2 * c / ((1 : ℕ) * (1 : ℝ)) + c ^ 2 / (((1 : ℕ) : ℝ) ^ 2 * (1 : ℝ) ^ 2) =
        (1 + c) ^ 2 := by push_cast; ring
    rw [hsq]
    have h1c : 1 + c = Real.exp (0.4999 : ℝ) := by dsimp only [c]; ring
    rw [h1c, ← Real.exp_nat_mul, Real.log_exp]; norm_num
  have hepsp'_pos : 0 < objPerturbEpsPrime 1 1 1 c := by rw [hepsp'_eq]; norm_num
  let loss (z : ℝ) : ℝ := Real.log (1 + Real.exp (-4 * c * z)) / (4 * c)
  let dloss (z : ℝ) : ℝ := -1 / (1 + Real.exp (4 * c * z))
  obtain ⟨hlr_conv, hlr_d1, _, hlr_l1, _, _⟩ := lrLoss_props
  have hloss_eq : ∀ z, loss z = lrLoss (4 * c * z) / (4 * c) := fun z => by
    dsimp only [loss, lrLoss]; congr 2; ring
  have hnn : ∀ z, 0 ≤ loss z := fun z => by
    dsimp only [loss]
    exact div_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-4 * c * z)])) (by positivity)
  have hd1 : ∀ z, HasDerivAt loss (dloss z) z := fun z => by
    have h1 : HasDerivAt (fun t : ℝ => lrLoss (4 * c * t) / (4 * c))
        ((-1 / (1 + Real.exp (4 * c * z))) * (4 * c * 1) / (4 * c)) z :=
      ((hlr_d1 (4 * c * z)).comp z ((hasDerivAt_id z).const_mul (4 * c))).div_const (4 * c)
    have hfn : (fun t : ℝ => lrLoss (4 * c * t) / (4 * c)) = loss := funext fun t => (hloss_eq t).symm
    rw [hfn] at h1
    exact h1.congr_deriv (by dsimp only [dloss]; field_simp [hc_pos.ne'])
  have hconv : ConvexOn ℝ Set.univ loss := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    rw [hloss_eq, hloss_eq, hloss_eq]
    have h := hlr_conv.2 (Set.mem_univ (4 * c * x)) (Set.mem_univ (4 * c * y)) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    have harg : 4 * c * (a * x + b * y) = a * (4 * c * x) + b * (4 * c * y) := by ring
    rw [harg]
    calc lrLoss (a * (4 * c * x) + b * (4 * c * y)) / (4 * c)
        ≤ (a * lrLoss (4 * c * x) + b * lrLoss (4 * c * y)) / (4 * c) :=
          div_le_div_of_nonneg_right h (by positivity)
      _ = a * (lrLoss (4 * c * x) / (4 * c)) + b * (lrLoss (4 * c * y) / (4 * c)) := by ring
  have hlip1 : ∀ z, |dloss z| ≤ 1 := fun z => hlr_l1 (4 * c * z)
  let D : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ := fun _ => (0, 1)
  have hD : binaryValidDataset D := fun _ => ⟨by simp [D], Or.inl rfl⟩
  have hfStar : ∀ f, ermObj 1 l2Reg loss D 0 ≤ ermObj 1 l2Reg loss D f := fun f => by
    dsimp only [ermObj, l2Reg, D]
    simp only [inner_zero_right, mul_zero, norm_zero, zero_pow two_ne_zero, add_zero]
    linarith [sq_nonneg ‖f‖]
  have hres := hclaim 1 1 Nat.one_pos Nat.one_pos 1 1 c (Real.exp (-1))
    one_pos one_pos hc_pos.le (Real.exp_pos _) hepsp'_pos
    l2Reg id loss dloss hasGradientAt_l2Reg stronglyConvex_l2Reg
    hnn hconv hd1 hlip1 D hD 0 hfStar
  dsimp only at hres
  set beta : ℝ := objPerturbEpsPrime 1 1 1 c / 2
  have hbeta_eq : beta = 0.0001 := by dsimp only [beta]; rw [hepsp'_eq]; norm_num
  have hbeta_pos : 0 < beta := by rw [hbeta_eq]; norm_num
  have hbound_eq : 4 * ((1 : ℕ) : ℝ) ^ 2 * (Real.log (((1 : ℕ) : ℝ) / Real.exp (-1))) ^ 2 /
      ((1 : ℝ) * ((1 : ℕ) : ℝ) ^ 2 * (1 : ℝ) ^ 2) = 4 := by
    push_cast; simp [Real.exp_neg, Real.log_exp]
  rw [hbound_eq] at hres
  have hsol_eq : ∀ b : EuclideanSpace ℝ (Fin 1), objPerturbSol 1 0 l2Reg loss D b = -b := by
    intro b
    have hbij := objPerturb_bijection Nat.one_pos one_pos le_rfl hasGradientAt_l2Reg
      stronglyConvex_l2Reg hconv hd1 D b
    obtain ⟨f0', ⟨_, hm0⟩, hu0⟩ := hbij
    have hex : ∃! f, ∀ w, objPerturbObj 1 0 l2Reg loss D b f ≤ objPerturbObj 1 0 l2Reg loss D b w :=
      ⟨f0', hm0, fun y hy => by
        have hg0 := grad_eq_zero_of_isMin (objPerturb_hasGradientAt Nat.one_pos 1 0 hasGradientAt_l2Reg hd1 D b y) hy
        have hsub0 := (smul_eq_zero.mp hg0).resolve_left (by norm_num)
        exact hu0 y ⟨(sub_eq_zero.mp hsub0).symm, hy⟩⟩
    have hmin_nb : ∀ w, objPerturbObj 1 0 l2Reg loss D b (-b) ≤ objPerturbObj 1 0 l2Reg loss D b w := by
      intro w
      dsimp only [objPerturbObj, ermObj, l2Reg, D]
      simp only [Nat.cast_one, one_div, inv_one, one_mul, Fin.sum_univ_one,
        inner_zero_right, mul_zero, zero_div, zero_mul, add_zero]
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖w + b‖ ^ 2 := by positivity
      have hadd := norm_add_sq_real w b
      rw [real_inner_comm] at hadd
      rw [norm_neg, inner_neg_right, real_inner_self_eq_norm_sq]
      linarith
    dsimp only [objPerturbSol]; rw [dif_pos hex]
    exact hex.unique (Classical.choose_spec hex).1 hmin_nb
  have hprob_eq : (objPerturbMeasure 1 0 beta l2Reg loss D).real
      {f | ermObj 1 l2Reg loss D f ≤ ermObj 1 l2Reg loss D 0 + 4} =
      1 - Real.exp (-beta * (2 * Real.sqrt 2)) := by
    have hS_meas : MeasurableSet {f : EuclideanSpace ℝ (Fin 1) |
        ermObj 1 l2Reg loss D f ≤ ermObj 1 l2Reg loss D 0 + 4} := by
      have heq : {f : EuclideanSpace ℝ (Fin 1) | ermObj 1 l2Reg loss D f ≤ ermObj 1 l2Reg loss D 0 + 4} =
          {f | ‖f‖ ≤ 2 * Real.sqrt 2} := by
        ext f; dsimp only [ermObj, l2Reg, D]
        simp only [Set.mem_setOf_eq, Nat.cast_one, one_div, inv_one, one_mul, Fin.sum_univ_one,
          inner_zero_right, mul_zero, norm_zero, zero_pow two_ne_zero, add_zero]
        rw [add_le_add_iff_left]
        constructor <;> intro h <;> nlinarith [norm_nonneg f, Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [heq]; exact (isClosed_le continuous_norm continuous_const).measurableSet
    have hpre : objPerturbSol 1 0 l2Reg loss D ⁻¹'
          {f | ermObj 1 l2Reg loss D f ≤ ermObj 1 l2Reg loss D 0 + 4} =
        {b : EuclideanSpace ℝ (Fin 1) | ‖b‖ ≤ 2 * Real.sqrt 2} := by
      ext b; rw [Set.mem_preimage, hsol_eq b]
      dsimp only [ermObj, l2Reg, D]
      simp only [Set.mem_setOf_eq, Nat.cast_one, one_div, inv_one, one_mul, Fin.sum_univ_one,
        inner_zero_right, mul_zero, norm_zero, zero_pow two_ne_zero, add_zero, norm_neg]
      rw [add_le_add_iff_left]
      constructor <;> intro h <;> nlinarith [norm_nonneg b, Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [MeasureTheory.measureReal_def]
    dsimp only [objPerturbMeasure]
    rw [MeasureTheory.Measure.map_apply (objPerturbSol_continuous Nat.one_pos one_pos le_rfl
      hasGradientAt_l2Reg stronglyConvex_l2Reg hconv hd1 D).measurable hS_meas, hpre]
    have hnorm_map := outputPerturbMeasure_norm_eq_gamma Nat.one_pos hbeta_pos
    have hgam_eq : outputPerturbMeasure 1 beta 0 {b | ‖b‖ ≤ 2 * Real.sqrt 2} =
        expMeasure (1 / beta) (Set.Iic (2 * Real.sqrt 2)) := by
      change outputPerturbMeasure 1 beta 0 ((fun b => ‖b‖) ⁻¹' Set.Iic (2 * Real.sqrt 2)) = _
      rw [← MeasureTheory.Measure.map_apply continuous_norm.measurable measurableSet_Iic, hnorm_map]; rfl
    rw [hgam_eq]
    have hIoi := expMeasure_Ioi_eq (one_div_pos.mpr hbeta_pos) (by positivity : 0 ≤ 2 * Real.sqrt 2)
    have harg : -(2 * Real.sqrt 2) / (1 / beta) = -beta * (2 * Real.sqrt 2) := by field_simp [hbeta_pos.ne']
    rw [harg] at hIoi
    have hu : expMeasure (1 / beta) (Set.Iic (2 * Real.sqrt 2)) +
        expMeasure (1 / beta) (Set.Ioi (2 * Real.sqrt 2)) = 1 := by
      rw [← MeasureTheory.measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
        Set.Iic_union_Ioi, expMeasure_univ (one_div_pos.mpr hbeta_pos)]
    rw [hIoi] at hu
    have hsum : ENNReal.ofReal (1 - Real.exp (-beta * (2 * Real.sqrt 2))) +
        ENNReal.ofReal (Real.exp (-beta * (2 * Real.sqrt 2))) = 1 := by
      rw [← ENNReal.ofReal_add (by
          have : Real.exp (-beta * (2 * Real.sqrt 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg 2])
          linarith) (Real.exp_pos _).le, sub_add_cancel, ENNReal.ofReal_one]
    rw [add_comm] at hu
    rw [add_comm (ENNReal.ofReal (1 - Real.exp (-beta * (2 * Real.sqrt 2))))] at hsum
    have hval := (ENNReal.add_right_inj (ENNReal.ofReal_ne_top (r := Real.exp (-beta * (2 * Real.sqrt 2))))).mp
      (hu.trans hsum.symm)
    rw [hval, ENNReal.toReal_ofReal (by
      have : Real.exp (-beta * (2 * Real.sqrt 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg 2])
      linarith)]
  rw [hprob_eq, hbeta_eq] at hres
  have hsq2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hlt : Real.exp (-1) < Real.exp (-(0.0001 : ℝ) * (2 * Real.sqrt 2)) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

-- Helper: exact 1D tail of outputPerturbMeasure 1 beta 0
lemma outputPerturbMeasure_one_tail {beta R : ℝ} (hbeta : 0 < beta) (hR : 0 ≤ R) :
    outputPerturbMeasure 1 beta 0 {b : EuclideanSpace ℝ (Fin 1) | R ≤ ‖b‖} =
      ENNReal.ofReal (Real.exp (-beta * R)) := by
  have hmap := outputPerturbMeasure_norm_eq_gamma Nat.one_pos hbeta
  have heq : outputPerturbMeasure 1 beta 0 {b : EuclideanSpace ℝ (Fin 1) | R ≤ ‖b‖} =
      expMeasure (1 / beta) (Set.Ici R) := by
    change outputPerturbMeasure 1 beta 0 ((fun b => ‖b‖) ⁻¹' Set.Ici R) = _
    rw [← MeasureTheory.Measure.map_apply continuous_norm.measurable measurableSet_Ici, hmap]; rfl
  rw [heq]
  have hIoi := expMeasure_Ioi_eq (one_div_pos.mpr hbeta) hR
  have harg : -R / (1 / beta) = -beta * R := by field_simp [hbeta.ne']
  rw [harg] at hIoi
  have hsing : expMeasure (1 / beta) {R} = 0 := by
    dsimp only [expMeasure, gammaMeasure]
    rw [MeasureTheory.withDensity_apply _ (measurableSet_singleton R)]
    simp [MeasureTheory.Measure.restrict_singleton]
  have hsplit : Set.Ici R = {R} ∪ Set.Ioi R := by
    ext x; simp [le_iff_eq_or_lt, eq_comm]
  rw [hsplit, MeasureTheory.measure_union (by simp [Set.disjoint_left]) measurableSet_Ioi,
    hsing, zero_add, hIoi]

-- Refutation of claim_8: Corollary 5 (cor:accuracylr) as printed (delta < 1/2 dropped).
theorem refute_claim_8 : ¬ claim_8 := by
  intro hclaim
  obtain ⟨C, _hC, hpart1, _⟩ := hclaim
  let M : ℝ := max C 1
  have hM_ge1 : 1 ≤ M := le_max_right C 1
  have hC_le_M : C ≤ M := le_max_left C 1
  have hM_pos : 0 < M := by linarith
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let p : ℝ := 1 / (1 + Real.exp 1)
  have hp_pos : 0 < p := by positivity
  have hp_lt1 : p < 1 := by dsimp only [p]; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos 1]
  let P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac (e0, (1 : ℝ)) +
    ENNReal.ofReal p • MeasureTheory.Measure.dirac (e0, (-1 : ℝ))
  haveI : MeasureTheory.IsProbabilityMeasure P := by
    refine ⟨?_⟩
    dsimp only [P]
    simp only [MeasureTheory.Measure.coe_add, MeasureTheory.Measure.coe_smul, Pi.add_apply,
      Pi.smul_apply, MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp_pos.le, sub_add_cancel, ENNReal.ofReal_one]
  have hbin : ∀ᵐ q ∂P, ‖q.1‖ ≤ 1 ∧ (q.2 = 1 ∨ q.2 = -1) := by
    rw [MeasureTheory.ae_iff]
    dsimp only [P]
    have hsm : MeasurableSet {q : EuclideanSpace ℝ (Fin 1) × ℝ | ¬ (‖q.1‖ ≤ 1 ∧ (q.2 = 1 ∨ q.2 = -1))} :=
      ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isClosed_eq continuous_snd continuous_const).union
          (isClosed_eq continuous_snd continuous_const))).measurableSet.compl
    simp [hsm, he0_norm]
  let epsg : ℝ := 1 / 200
  let s : ℝ := 1 / (80000 * M)
  have hs_pos : 0 < s := by positivity
  have hs_le1 : s ≤ 1 := by dsimp only [s]; rw [div_le_one (by positivity)]; linarith
  let delta : ℝ := Real.exp (-s)
  have hdelta_pos : 0 < delta := Real.exp_pos _
  let epsp : ℝ := 800 / s
  have hepsp_pos : 0 < epsp := by positivity
  have hlog_inv : Real.log (1 / delta) = s := by
    dsimp only [delta]; rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hlog_d : Real.log (((1 : ℕ) : ℝ) / delta) = s := by simpa using hlog_inv
  have hsqrt_le : epsg ^ ((3 : ℝ) / 2) ≥ 1 / 3000 := by
    have hsq : (epsg ^ ((3 : ℝ) / 2)) ^ 2 = epsg ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ epsg)]; norm_num
    have hnn : 0 ≤ epsg ^ ((3 : ℝ) / 2) := by positivity
    have : (1 / 3000 : ℝ) ^ 2 ≤ epsg ^ 3 := by dsimp only [epsg]; norm_num
    nlinarith
  have hn_gt : ((1 : ℕ) : ℝ) > C * max
      (‖e0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
      (max
        (((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) / delta) * ‖e0‖ / (epsg * epsp))
        (((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) / delta) * ‖e0‖ ^ 2 /
          (epsg ^ ((3 : ℝ) / 2) * epsp))) := by
    have ht1 : ‖e0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2 = 40000 * s := by
      rw [he0_norm, hlog_inv]; dsimp only [epsg]; ring
    have ht2 : ((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) / delta) * ‖e0‖ / (epsg * epsp) ≤ 40000 * s := by
      rw [he0_norm, hlog_d]; push_cast
      have hden : 1 ≤ epsg * epsp := by
        dsimp only [epsg, epsp]; rw [show 1 / 200 * (800 / s) = 4 / s by ring]
        rw [le_div_iff₀ hs_pos]; linarith
      calc 1 * s * 1 / (epsg * epsp) = s / (epsg * epsp) := by ring
        _ ≤ s / 1 := div_le_div_of_nonneg_left hs_pos.le one_pos hden
        _ ≤ 40000 * s := by linarith
    have ht3 : ((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) / delta) * ‖e0‖ ^ 2 /
        (epsg ^ ((3 : ℝ) / 2) * epsp) ≤ 40000 * s := by
      rw [he0_norm, hlog_d]; push_cast
      have hden : 1 ≤ epsg ^ ((3 : ℝ) / 2) * epsp := by
        have h1 : (1 / 3000 : ℝ) * (800 / s) ≤ epsg ^ ((3 : ℝ) / 2) * epsp :=
          mul_le_mul_of_nonneg_right hsqrt_le hepsp_pos.le
        have h2 : 1 ≤ (1 / 3000 : ℝ) * (800 / s) := by
          rw [show (1 / 3000 : ℝ) * (800 / s) = 4 / (15 * s) by ring, le_div_iff₀ (by positivity)]
          dsimp only [s]
          have : 15 * (1 / (80000 * M)) ≤ 1 := by
            rw [mul_one_div, div_le_one (by positivity)]; linarith
          linarith
        linarith
      calc 1 * s * 1 ^ 2 / (epsg ^ ((3 : ℝ) / 2) * epsp)
          = s / (epsg ^ ((3 : ℝ) / 2) * epsp) := by ring
        _ ≤ s / 1 := div_le_div_of_nonneg_left hs_pos.le one_pos hden
        _ ≤ 40000 * s := by linarith
    have hmax_le : max (‖e0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
        (max (((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) / delta) * ‖e0‖ / (epsg * epsp))
          (((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) / delta) * ‖e0‖ ^ 2 /
            (epsg ^ ((3 : ℝ) / 2) * epsp))) ≤ 40000 * s :=
      max_le ht1.le (max_le ht2 ht3)
    have hprod_lt : C * (40000 * s) < 1 := by
      have : C * (40000 * s) ≤ M * (40000 * s) := mul_le_mul_of_nonneg_right hC_le_M (by positivity)
      have heq : M * (40000 * s) = 1 / 2 := by dsimp only [s]; field_simp [hM_pos.ne']; ring
      linarith
    have hcm : C * max (‖e0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
        (max (((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) / delta) * ‖e0‖ / (epsg * epsp))
          (((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) / delta) * ‖e0‖ ^ 2 /
            (epsg ^ ((3 : ℝ) / 2) * epsp))) ≤ C * (40000 * s) :=
      mul_le_mul_of_nonneg_left hmax_le _hC.le
    push_cast; linarith
  have hres := hpart1 1 1 Nat.one_pos Nat.one_pos epsg epsp delta
    (by positivity) hepsp_pos hdelta_pos P hbin e0 hn_gt
  dsimp only at hres
  have hlam_eq : epsg / ‖e0‖ ^ 2 = 1 / 200 := by rw [he0_norm]; dsimp only [epsg]; norm_num
  have hbeta_eq : ((1 : ℕ) : ℝ) * (epsg / ‖e0‖ ^ 2) * epsp / 2 = 2 / s := by
    rw [hlam_eq]; dsimp only [epsp]; push_cast; field_simp [hs_pos.ne']; ring
  set beta : ℝ := ((1 : ℕ) : ℝ) * (epsg / ‖e0‖ ^ 2) * epsp / 2
  have hbeta_pos : 0 < beta := by rw [hbeta_eq]; positivity
  have hL_eq : ∀ f : EuclideanSpace ℝ (Fin 1),
      expectedLoss P lrLoss f = (1 - p) * lrLoss (f 0) + p * lrLoss (-(f 0)) := by
    intro f
    dsimp only [expectedLoss, P]
    have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × ℝ => lrLoss (q.2 * inner ℝ f q.1)) :=
      (continuous_iff_continuousAt.mpr fun z => (lrLoss_props.2.1 z).continuousAt).comp
        (continuous_snd.mul (continuous_const.inner continuous_fst))
    have hi1 : MeasureTheory.Integrable (fun q : EuclideanSpace ℝ (Fin 1) × ℝ => lrLoss (q.2 * inner ℝ f q.1))
        (ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac (e0, (1 : ℝ))) :=
      (MeasureTheory.integrable_dirac (a := (e0, (1 : ℝ))) (by simp [enorm_lt_top])).smul_measure ENNReal.ofReal_ne_top
    have hi2 : MeasureTheory.Integrable (fun q : EuclideanSpace ℝ (Fin 1) × ℝ => lrLoss (q.2 * inner ℝ f q.1))
        (ENNReal.ofReal p • MeasureTheory.Measure.dirac (e0, (-1 : ℝ))) :=
      (MeasureTheory.integrable_dirac (a := (e0, (-1 : ℝ))) (by simp [enorm_lt_top])).smul_measure ENNReal.ofReal_ne_top
    rw [MeasureTheory.integral_add_measure hi1 hi2,
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac' _ _ hcont.stronglyMeasurable,
      MeasureTheory.integral_dirac' _ _ hcont.stronglyMeasurable]
    simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p), ENNReal.toReal_ofReal hp_pos.le,
      e0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
  have hL_good : ∀ f : EuclideanSpace ℝ (Fin 1),
      expectedLoss P lrLoss f ≤ expectedLoss P lrLoss e0 + epsg → 0 ≤ f 0 ∧ f 0 ≤ 2 := by
    let g (t : ℝ) : ℝ := (1 - p) * lrLoss t + p * lrLoss (-t)
    let dg (t : ℝ) : ℝ := (1 - p) * (-1 / (1 + Real.exp t)) + p * (1 / (1 + Real.exp (-t)))
    have hdg : ∀ t, HasDerivAt g (dg t) t := fun t => by
      have h1 := (lrLoss_props.2.1 t).const_mul (1 - p)
      have h2 := ((lrLoss_props.2.1 (-t)).comp t (hasDerivAt_neg t)).const_mul p
      refine (h1.add h2).congr_deriv ?_
      dsimp only [dg]; ring
    have hdg_eq : ∀ t, dg t = (Real.exp t - Real.exp 1) / ((1 + Real.exp 1) * (1 + Real.exp t)) := by
      intro t
      dsimp only [dg, p]
      have he1 : 1 + Real.exp 1 ≠ 0 := by positivity
      have het : 1 + Real.exp t ≠ 0 := by positivity
      have hemt : 1 + Real.exp (-t) = (1 + Real.exp t) / Real.exp t := by
        rw [Real.exp_neg]; field_simp [(Real.exp_pos t).ne']; ring
      rw [hemt]; field_simp [he1, het, (Real.exp_pos t).ne']; ring
    have he_gt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he_lt : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hg_mono : StrictMonoOn g (Set.Ici 1) :=
      strictMonoOn_of_deriv_pos (convex_Ici 1)
        (continuous_iff_continuousAt.mpr fun t => (hdg t).continuousAt).continuousOn
        (fun t ht => by
          rw [interior_Ici] at ht; rw [(hdg t).deriv, hdg_eq]
          exact div_pos (by linarith only [Real.exp_lt_exp.mpr (Set.mem_Ioi.mp ht)]) (by positivity))
    have hg_anti : StrictAntiOn g (Set.Iic 1) :=
      strictAntiOn_of_deriv_neg (convex_Iic 1)
        (continuous_iff_continuousAt.mpr fun t => (hdg t).continuousAt).continuousOn
        (fun t ht => by
          rw [interior_Iic] at ht; rw [(hdg t).deriv, hdg_eq]
          exact div_neg_of_neg_of_pos (by linarith only [Real.exp_lt_exp.mpr (Set.mem_Iio.mp ht)]) (by positivity))
    have hg_ge2 : g 1 + epsg < g 2 := by
      obtain ⟨ξ, ⟨hξ1, hξ2⟩, hEq⟩ := exists_deriv_eq_slope g (by norm_num : (1.5 : ℝ) < 2)
        (continuous_iff_continuousAt.mpr fun t => (hdg t).continuousAt).continuousOn
        (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
      rw [(hdg ξ).deriv] at hEq
      have hhalf : (1.5 : ℝ) ≤ Real.exp 0.5 := by
        have hsq : (Real.exp 0.5) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [hsq, he_gt, Real.exp_pos 0.5]
      have hnum : (1 : ℝ) ≤ Real.exp ξ - Real.exp 1 := by
        have h1 : Real.exp 1.5 ≤ Real.exp ξ := Real.exp_le_exp.mpr hξ1.le
        have h2 : Real.exp 1.5 = Real.exp 1 * Real.exp 0.5 := by rw [← Real.exp_add]; norm_num
        nlinarith only [h1, h2, hhalf, he_gt]
      have hden : (1 + Real.exp 1) * (1 + Real.exp ξ) ≤ 40 := by
        have h1 : Real.exp ξ ≤ Real.exp 2 := Real.exp_le_exp.mpr hξ2.le
        have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [h1, h2, he_lt, Real.exp_pos 1]
      have hdg_lb : 1 / 40 ≤ dg ξ := by
        rw [hdg_eq]; calc (1 : ℝ) / 40 ≤ (Real.exp ξ - Real.exp 1) / 40 := by linarith only [hnum]
          _ ≤ (Real.exp ξ - Real.exp 1) / ((1 + Real.exp 1) * (1 + Real.exp ξ)) :=
              div_le_div_of_nonneg_left (by linarith only [hnum]) (by positivity) hden
      have hg15 : g 1 ≤ g 1.5 := hg_mono.monotoneOn (Set.mem_Ici.mpr le_rfl) (by simp; norm_num) (by norm_num)
      have hdiff : g 2 - g 1.5 = 0.5 * dg ξ := by rw [hEq]; ring
      dsimp only [epsg]; linarith only [hdg_lb, hg15, hdiff]
    have hg_le0 : g 1 + epsg < g 0 := by
      obtain ⟨ξ, ⟨hξ1, hξ2⟩, hEq⟩ := exists_deriv_eq_slope g (by norm_num : (0 : ℝ) < 0.5)
        (continuous_iff_continuousAt.mpr fun t => (hdg t).continuousAt).continuousOn
        (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
      rw [(hdg ξ).deriv] at hEq
      have hhalf : Real.exp 0.5 ≤ (1.75 : ℝ) := by
        have hsq : (Real.exp 0.5) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [hsq, he_lt, Real.exp_pos 0.5]
      have hnum : Real.exp ξ - Real.exp 1 ≤ -0.9 := by
        have h1 : Real.exp ξ ≤ Real.exp 0.5 := Real.exp_le_exp.mpr hξ2.le
        linarith only [h1, hhalf, he_gt]
      have hden : (1 + Real.exp 1) * (1 + Real.exp ξ) ≤ 16 := by
        have h1 : Real.exp ξ ≤ Real.exp 0.5 := Real.exp_le_exp.mpr hξ2.le
        nlinarith only [h1, hhalf, he_lt, Real.exp_pos 1, Real.exp_pos ξ]
      have hdg_ub : dg ξ ≤ -0.9 / 16 := by
        rw [hdg_eq]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hnum, hden, Real.exp_pos 1, Real.exp_pos ξ]
      have hg05 : g 1 ≤ g 0.5 := hg_anti.antitoneOn (by simp; norm_num) (Set.mem_Iic.mpr le_rfl) (by norm_num)
      have hdiff : g 0.5 - g 0 = 0.5 * dg ξ := by rw [hEq]; ring
      dsimp only [epsg]; linarith only [hdg_ub, hg05, hdiff]
    intro f hf
    rw [hL_eq f, hL_eq e0] at hf
    change g (f 0) ≤ g 1 + epsg at hf
    constructor
    · by_contra hlt; push_neg at hlt
      have h1 : g 0 < g (f 0) := hg_anti (Set.mem_Iic.mpr (by linarith : f 0 ≤ 1)) (Set.mem_Iic.mpr (by norm_num)) hlt
      linarith
    · by_contra hgt; push_neg at hgt
      have h1 : g 2 < g (f 0) := hg_mono (Set.mem_Ici.mpr (by norm_num : (1 : ℝ) ≤ 2)) (Set.mem_Ici.mpr (by linarith)) hgt
      linarith
  have hsol_gt : ∀ y : ℝ, y = 1 ∨ y = -1 →
      let D : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ := fun _ => (e0, y)
      3 ≤ |ermSol (1 / 200) l2Reg lrLoss D 0| := by
    intro y hy D
    obtain ⟨hconv_lr, hd1_lr, _, _, _, _⟩ := lrLoss_props
    have hex := stronglyConvex_existsUnique_min (by norm_num : (0 : ℝ) < 1 / 200)
      (fun f => ermObj_hasGradientAt (1 / 200) hasGradientAt_l2Reg hd1_lr D f)
      (ermObj_stronglyConvex (by norm_num : (0 : ℝ) < 1 / 200) stronglyConvex_l2Reg hconv_lr D)
    set fS := ermSol (1 / 200) l2Reg lrLoss D
    have hmin : ∀ w, ermObj (1 / 200) l2Reg lrLoss D fS ≤ ermObj (1 / 200) l2Reg lrLoss D w := by
      dsimp only [fS, ermSol]; rw [dif_pos hex]; exact (Classical.choose_spec hex).1
    have hg0 := grad_eq_zero_of_isMin
      (ermObj_hasGradientAt (1 / 200) hasGradientAt_l2Reg hd1_lr D fS) hmin
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hg0
    have hsingle : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1 := by simp
    simp only [D, Fin.sum_univ_one, Nat.cast_one, one_div, inv_one, one_mul,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, e0,
      hsingle, mul_one] at hcoord
    have he3 : Real.exp 3 < 27 := by
      have hp : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have he_lt : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
      rw [hp]; have h1 := mul_self_lt_mul_self (Real.exp_pos 1).le he_lt
      nlinarith [Real.exp_pos 1]
    rcases hy with rfl | rfl
    · simp only [one_mul, neg_div, one_div] at hcoord
      have hpos : 0 < fS 0 := by
        have h1 : 0 < (1 + Real.exp (fS 0))⁻¹ := by positivity
        linarith
      rw [abs_of_pos hpos]
      by_contra hlt; push_neg at hlt
      have hexp : Real.exp (fS 0) < 27 := lt_trans (Real.exp_lt_exp.mpr hlt) he3
      have hfrac : (1 : ℝ) / 28 < (1 + Real.exp (fS 0))⁻¹ := by
        rw [← one_div]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
    · simp only [neg_one_mul, neg_neg, neg_div, one_div] at hcoord
      have hneg : fS 0 < 0 := by
        have h1 : 0 < (1 + Real.exp (-(fS 0)))⁻¹ := by positivity
        linarith
      rw [abs_of_neg hneg]
      by_contra hlt; push_neg at hlt
      have hexp : Real.exp (-(fS 0)) < 27 := lt_trans (Real.exp_lt_exp.mpr hlt) he3
      have hfrac : (1 : ℝ) / 28 < (1 + Real.exp (-(fS 0)))⁻¹ := by
        rw [← one_div]; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
  let μn := MeasureTheory.Measure.pi (fun _ : Fin 1 => P)
  let ν := outputPerturbMeasure 1 beta 0
  haveI : MeasureTheory.IsProbabilityMeasure μn := inferInstance
  haveI : MeasureTheory.IsProbabilityMeasure ν := ⟨outputPerturbMeasure_univ 1 hbeta_pos 0⟩
  have hpi_ae : ∀ᵐ D ∂μn, D 0 = (e0, (1 : ℝ)) ∨ D 0 = (e0, (-1 : ℝ)) := by
    have h1 : ∀ᵐ q ∂P, q = (e0, (1 : ℝ)) ∨ q = (e0, (-1 : ℝ)) := by
      rw [MeasureTheory.ae_iff]
      dsimp only [P]
      have hm : MeasurableSet {q : EuclideanSpace ℝ (Fin 1) × ℝ | ¬ (q = (e0, (1 : ℝ)) ∨ q = (e0, (-1 : ℝ)))} :=
        ((isClosed_singleton (x := (e0, (1 : ℝ)))).union
          (isClosed_singleton (x := (e0, (-1 : ℝ))))).measurableSet.compl
      simp [hm]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => P) 0).quasiMeasurePreserving.ae h1
  let good : Set ((Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ) × EuclideanSpace ℝ (Fin 1)) :=
    {q | expectedLoss P lrLoss (alg1Out (epsg / ‖e0‖ ^ 2) lrLoss q.1 q.2) ≤
      expectedLoss P lrLoss e0 + epsg}
  have hsub : good ⊆ (Set.univ ×ˢ {b : EuclideanSpace ℝ (Fin 1) | 1 ≤ ‖b‖}) ∪
      {q | ¬ (q.1 0 = (e0, (1 : ℝ)) ∨ q.1 0 = (e0, (-1 : ℝ)))} := by
    intro q hq
    by_cases hD : q.1 0 = (e0, (1 : ℝ)) ∨ q.1 0 = (e0, (-1 : ℝ))
    · left; refine ⟨Set.mem_univ _, ?_⟩
      obtain ⟨hlo, hhi⟩ := hL_good _ hq
      dsimp only [alg1Out] at hlo hhi
      rw [hlam_eq] at hlo hhi
      have hDeq : ∀ y, q.1 0 = (e0, y) → q.1 = fun _ : Fin 1 => (e0, y) := fun y hy => by
        funext i; fin_cases i; exact hy
      have hfS_abs : 3 ≤ |ermSol (1 / 200) l2Reg lrLoss q.1 0| := by
        rcases hD with h1 | h2
        · rw [hDeq 1 h1]; exact hsol_gt 1 (Or.inl rfl)
        · rw [hDeq (-1) h2]; exact hsol_gt (-1) (Or.inr rfl)
      have hb0 : 1 ≤ |q.2 0| := by
        have hadd : (ermSol (1 / 200) l2Reg lrLoss q.1 + q.2) 0 =
            ermSol (1 / 200) l2Reg lrLoss q.1 0 + q.2 0 := rfl
        rw [hadd] at hlo hhi
        rcases abs_cases (ermSol (1 / 200) l2Reg lrLoss q.1 0) with ⟨he, _⟩ | ⟨he, _⟩ <;>
          rw [he] at hfS_abs
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      calc (1 : ℝ) ≤ |q.2 0| := hb0
        _ = ‖q.2‖ := by
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    · right; exact hD
  have hbad_ae0 : (μn.prod ν) {q | ¬ (q.1 0 = (e0, (1 : ℝ)) ∨ q.1 0 = (e0, (-1 : ℝ)))} = 0 := by
    have heq_set : {q : (Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ) × EuclideanSpace ℝ (Fin 1) |
          ¬ (q.1 0 = (e0, (1 : ℝ)) ∨ q.1 0 = (e0, (-1 : ℝ)))} =
        {D | ¬ (D 0 = (e0, (1 : ℝ)) ∨ D 0 = (e0, (-1 : ℝ)))} ×ˢ Set.univ := by
      ext q; simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, and_true]
    rw [heq_set, MeasureTheory.Measure.prod_prod]
    have hz : μn {D | ¬ (D 0 = (e0, (1 : ℝ)) ∨ D 0 = (e0, (-1 : ℝ)))} = 0 := by
      simpa [MeasureTheory.ae_iff] using hpi_ae
    rw [hz, zero_mul]
  have hprob_ub : (μn.prod ν).real good ≤ Real.exp (-beta) := by
    have hm_ub : (μn.prod ν) good ≤ ENNReal.ofReal (Real.exp (-beta)) := by
      calc (μn.prod ν) good
          ≤ (μn.prod ν) ((Set.univ ×ˢ {b | 1 ≤ ‖b‖}) ∪
              {q | ¬ (q.1 0 = (e0, (1 : ℝ)) ∨ q.1 0 = (e0, (-1 : ℝ)))}) :=
            MeasureTheory.measure_mono hsub
        _ ≤ (μn.prod ν) (Set.univ ×ˢ {b | 1 ≤ ‖b‖}) +
              (μn.prod ν) {q | ¬ (q.1 0 = (e0, (1 : ℝ)) ∨ q.1 0 = (e0, (-1 : ℝ)))} :=
            MeasureTheory.measure_union_le _ _
        _ = ν {b | 1 ≤ ‖b‖} := by
            rw [hbad_ae0, add_zero, MeasureTheory.Measure.prod_prod, MeasureTheory.measure_univ, one_mul]
        _ = ENNReal.ofReal (Real.exp (-beta)) := by
            simpa using outputPerturbMeasure_one_tail hbeta_pos zero_le_one
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm_ub
    simpa [MeasureTheory.Measure.real, ENNReal.toReal_ofReal (Real.exp_pos _).le] using this
  have hreq_lb : s / 2 ≤ 1 - delta := by
    dsimp only [delta]
    have h1 : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    have hinv : Real.exp (-s) ≤ 1 / (1 + s) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) h1
    have h2 : 1 / (1 + s) ≤ 1 - s / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hexp_lt : Real.exp (-beta) < s / 2 := by
    rw [hbeta_eq]
    have h1 : 1 + 2 / s ≤ Real.exp (2 / s) := by linarith [Real.add_one_le_exp (2 / s)]
    have hinv : Real.exp (-(2 / s)) ≤ 1 / (1 + 2 / s) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) h1
    have h2 : 1 / (1 + 2 / s) < s / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : s * (1 + 2 / s) = s + 2 := by field_simp [hs_pos.ne']
      linarith
    linarith
  linarith

-- === MODULE: M17b_FixRefute9.lean ===
-- ============================================================================
-- Refutation of claim_9: Corollary 6 (cor:accuracysvm) as printed
-- (clause 2 keeps c = 1/4 unconditionally without h <= 1).
-- ============================================================================

theorem refute_claim_9 : ¬ claim_9 := by
  intro hclaim
  obtain ⟨C, _hC, _, hpart2⟩ := hclaim
  let M : ℝ := max C 1
  have hM_ge1 : 1 ≤ M := le_max_right C 1
  have hC_le_M : C ≤ M := le_max_left C 1
  have hM_pos : 0 < M := by linarith
  let h : ℝ := 10000 * M ^ 2
  have hh_pos : 0 < h := by positivity
  have hh_ge : (10000 : ℝ) ≤ h := by dsimp only [h]; nlinarith
  let epsg : ℝ := 1 / 4
  let delta : ℝ := 1 / 4
  let epsp : ℝ := 1 / (10 * h)
  have hepsp_pos : 0 < epsp := by positivity
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let f0 : EuclideanSpace ℝ (Fin 1) := (h + 1) • e0
  have hf0_norm : ‖f0‖ = h + 1 := by
    rw [norm_smul, he0_norm, Real.norm_eq_abs, abs_of_pos (by linarith), mul_one]
  let P : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    MeasureTheory.Measure.dirac (e0, (1 : ℝ))
  haveI : MeasureTheory.IsProbabilityMeasure P := inferInstance
  have hbin : ∀ᵐ q ∂P, ‖q.1‖ ≤ 1 ∧ (q.2 = 1 ∨ q.2 = -1) := by
    rw [MeasureTheory.ae_iff]
    have hsm : MeasurableSet {q : EuclideanSpace ℝ (Fin 1) × ℝ | ¬ (‖q.1‖ ≤ 1 ∧ (q.2 = 1 ∨ q.2 = -1))} :=
      ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isClosed_eq continuous_snd continuous_const).union
          (isClosed_eq continuous_snd continuous_const))).measurableSet.compl
    simp [P, hsm, he0_norm]
  have hlog4_gt : (1.38 : ℝ) < Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith only [this, Real.log_two_gt_d9]
  have hlog4_lt : Real.log 4 < 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith only [this, Real.log_two_lt_d9]
  let t3 : ℝ := 40 * h * (h + 1) * Real.log 4
  have ht3_pos : 0 < t3 := by positivity
  have hmax_eq : max
      (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
      (max
        (‖f0‖ ^ 2 / (h * epsg * epsp))
        (((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) / delta) * ‖f0‖ / (epsg * epsp))) = t3 := by
    rw [hf0_norm]; push_cast
    have hd4 : (1 : ℝ) / delta = 4 := by dsimp only [delta]; norm_num
    rw [hd4]
    have he1 : (h + 1) ^ 2 * Real.log 4 / epsg ^ 2 = 16 * (h + 1) ^ 2 * Real.log 4 := by
      dsimp only [epsg]; ring
    have he2 : (h + 1) ^ 2 / (h * epsg * epsp) = 40 * (h + 1) ^ 2 := by
      dsimp only [epsg, epsp]; field_simp [hh_pos.ne']; ring
    have he3 : 1 * Real.log 4 * (h + 1) / (epsg * epsp) = t3 := by
      dsimp only [epsg, epsp, t3]; field_simp [hh_pos.ne']; ring
    rw [he1, he2, he3]
    have h2_le_3 : 40 * (h + 1) ^ 2 ≤ t3 := by
      dsimp only [t3]
      have hstep1 : 40 * (h + 1) ≤ 40 * h * Real.log 4 := by nlinarith only [hh_ge, hlog4_gt]
      nlinarith only [hstep1, hh_pos]
    have h1_le_3 : 16 * (h + 1) ^ 2 * Real.log 4 ≤ t3 := by
      dsimp only [t3]
      have hstep : 16 * (h + 1) ≤ 40 * h := by linarith only [hh_ge]
      have hstep2 : 16 * (h + 1) ^ 2 ≤ 40 * h * (h + 1) := by nlinarith only [hstep, hh_pos]
      nlinarith only [hstep2, hlog4_gt]
    rw [max_eq_right h2_le_3, max_eq_right h1_le_3]
  let n : ℕ := Nat.floor (M * t3) + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have hn_gt_M : M * t3 < (n : ℝ) := by
    dsimp only [n]; push_cast; exact Nat.lt_floor_add_one (M * t3)
  have hn_le_2M : (n : ℝ) ≤ 2 * M * t3 := by
    dsimp only [n]; push_cast
    have hfl : (Nat.floor (M * t3) : ℝ) ≤ M * t3 := Nat.floor_le (by positivity)
    have h1 : 1 ≤ M * t3 := by
      have ht3_ge : 1 ≤ t3 := by
        dsimp only [t3]
        have hs1 : (1 : ℝ) ≤ 40 * h * (h + 1) := by nlinarith only [hh_ge]
        nlinarith only [hs1, hlog4_gt]
      nlinarith only [ht3_ge, hM_ge1]
    linarith only [hfl, h1]
  have hn_gt : (n : ℝ) > C * max
      (‖f0‖ ^ 2 * Real.log (1 / delta) / epsg ^ 2)
      (max
        (‖f0‖ ^ 2 / (h * epsg * epsp))
        (((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) / delta) * ‖f0‖ / (epsg * epsp))) := by
    rw [hmax_eq]
    have : C * t3 ≤ M * t3 := mul_le_mul_of_nonneg_right hC_le_M ht3_pos.le
    linarith
  have hres := hpart2 1 n Nat.one_pos hn_pos epsg epsp delta h
    (by positivity) hepsp_pos (by positivity) hh_pos P hbin f0 hn_gt
  dsimp only at hres
  set lam : ℝ := epsg / ‖f0‖ ^ 2
  have hlam_eq : lam = 1 / (4 * (h + 1) ^ 2) := by
    dsimp only [lam, epsg]; rw [hf0_norm]
    field_simp [show h + 1 ≠ 0 by linarith]
  have hlam_pos : 0 < lam := by rw [hlam_eq]; positivity
  have hnlam_le : (n : ℝ) * lam ≤ 40 * M := by
    rw [hlam_eq]
    calc (n : ℝ) * (1 / (4 * (h + 1) ^ 2))
        ≤ (2 * M * t3) * (1 / (4 * (h + 1) ^ 2)) := by gcongr
      _ = 20 * M * (h / (h + 1)) * Real.log 4 := by
          dsimp only [t3]; field_simp [show (h + 1) ≠ 0 by linarith]; ring
      _ ≤ 20 * M * 1 * 2 := by
          have hdiv1 : h / (h + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          have hdiv_nn : 0 ≤ h / (h + 1) := by positivity
          have hstep : 20 * M * (h / (h + 1)) ≤ 20 * M := by nlinarith only [hdiv1, hM_pos]
          have hstep2 : (20 * M * (h / (h + 1))) * Real.log 4 ≤ (20 * M) * Real.log 4 :=
            mul_le_mul_of_nonneg_right hstep (by linarith only [hlog4_gt])
          nlinarith only [hstep2, hlog4_lt, hM_pos]
      _ = 40 * M := by ring
  have hepsp'_neg : objPerturbEpsPrime n lam epsp (1 / 4) < 0 := by
    dsimp only [objPerturbEpsPrime]
    have harg_ge : 1 + 1 / (80 * M) ≤
        1 + 2 * (1 / 4) / ((n : ℝ) * lam) + (1 / 4 : ℝ) ^ 2 / ((n : ℝ) ^ 2 * lam ^ 2) := by
      have h1 : 1 / (80 * M) ≤ 1 / (2 * ((n : ℝ) * lam)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h2 : 2 * (1 / 4 : ℝ) / ((n : ℝ) * lam) = 1 / (2 * ((n : ℝ) * lam)) := by ring
      have h3 : 0 ≤ (1 / 4 : ℝ) ^ 2 / ((n : ℝ) ^ 2 * lam ^ 2) := by positivity
      linarith
    have hlog_ge : 1 / (160 * M) ≤ Real.log (1 + 1 / (80 * M)) := by
      have hinv := Real.log_le_sub_one_of_pos (show 0 < (1 + 1 / (80 * M))⁻¹ by positivity)
      rw [Real.log_inv] at hinv
      have hfrac : 1 / (160 * M) ≤ 1 - (1 + 1 / (80 * M))⁻¹ := by
        have hx : 1 - (1 + 1 / (80 * M))⁻¹ = 1 / (80 * M + 1) := by
          field_simp [hM_pos.ne']; ring
        rw [hx]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hlog_mono : Real.log (1 + 1 / (80 * M)) ≤
        Real.log (1 + 2 * (1 / 4) / ((n : ℝ) * lam) + (1 / 4 : ℝ) ^ 2 / ((n : ℝ) ^ 2 * lam ^ 2)) :=
      Real.log_le_log (by positivity) harg_ge
    have hepsp_lt : epsp < 1 / (160 * M) := by
      dsimp only [epsp, h]
      exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    linarith
  set Delta : ℝ := objPerturbDelta n lam epsp (1 / 4)
  set beta : ℝ := objPerturbBeta n lam epsp (1 / 4)
  have hDelta_eq : Delta = (1 / 4) / ((n : ℝ) * (Real.exp (epsp / 4) - 1)) - lam := by
    dsimp only [Delta, objPerturbDelta]; rw [if_neg (not_lt.mpr hepsp'_neg.le)]
  have hbeta_eq : beta = epsp / 4 := by
    dsimp only [beta, objPerturbBeta]; rw [if_neg (not_lt.mpr hepsp'_neg.le)]; ring
  have hbeta_pos : 0 < beta := by rw [hbeta_eq]; positivity
  have hexp_ub : Real.exp (epsp / 4) - 1 ≤ epsp / 2 := by
    have hx_le : epsp / 4 ≤ 1 / 2 := by
      dsimp only [epsp]
      calc 1 / (10 * h) / 4 = 1 / (40 * h) := by ring
        _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hh_ge])
    have h1 : 1 - epsp / 4 ≤ Real.exp (-(epsp / 4)) := by linarith [Real.add_one_le_exp (-(epsp / 4))]
    have h2 : Real.exp (epsp / 4) ≤ 1 / (1 - epsp / 4) := by
      rw [le_div_iff₀ (by linarith)]
      have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (epsp / 4)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    have h3 : 1 / (1 - epsp / 4) - 1 ≤ epsp / 2 := by
      have hne : 1 - epsp / 4 ≠ 0 := by linarith
      have h4ne : 4 - epsp ≠ 0 := by linarith
      have heq : 1 / (1 - epsp / 4) - 1 = (epsp / 4) / (1 - epsp / 4) := by
        field_simp [hne, h4ne]; ring
      rw [heq, div_le_iff₀ (by linarith)]; nlinarith only [hx_le, hepsp_pos]
    linarith only [h2, h3]
  have hDelta_lb : 1 / (32 * M * (h + 1)) - lam ≤ Delta := by
    rw [hDelta_eq]
    have hnepsp_le : (n : ℝ) * epsp ≤ 16 * M * (h + 1) := by
      calc (n : ℝ) * epsp ≤ (2 * M * t3) * epsp := by gcongr
        _ = 8 * M * (h + 1) * Real.log 4 := by
            dsimp only [t3, epsp]; field_simp [hh_pos.ne']; ring
        _ ≤ 8 * M * (h + 1) * 2 := by
            have hmh : 0 ≤ 8 * M * (h + 1) := by positivity
            nlinarith only [hlog4_lt, hmh]
        _ = 16 * M * (h + 1) := by ring
    have hpos_e : 0 < Real.exp (epsp / 4) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    have hden_le : (n : ℝ) * (Real.exp (epsp / 4) - 1) ≤ 8 * M * (h + 1) := by
      nlinarith only [hexp_ub, hnepsp_le, show (0 : ℝ) < (n : ℝ) by positivity]
    have hdiv : 1 / (32 * M * (h + 1)) ≤ (1 / 4) / ((n : ℝ) * (Real.exp (epsp / 4) - 1)) := by
      rw [show (1 / 4 : ℝ) / ((n : ℝ) * (Real.exp (epsp / 4) - 1)) =
          1 / (4 * ((n : ℝ) * (Real.exp (epsp / 4) - 1))) by
            field_simp [show (n : ℝ) ≠ 0 by positivity, hpos_e.ne']]
      exact one_div_le_one_div_of_le (by positivity) (by linarith only [hden_le])
    linarith only [hdiv]
  have hDelta_nn : 0 ≤ Delta := by
    have hlam_small : lam ≤ 1 / (32 * M * (h + 1)) := by
      rw [hlam_eq]; exact one_div_le_one_div_of_le (by positivity) (by dsimp only [h]; nlinarith)
    linarith
  have hL_eq : ∀ f : EuclideanSpace ℝ (Fin 1), expectedLoss P (huberLoss h) f = huberLoss h (f 0) := by
    intro f
    dsimp only [expectedLoss, P]
    have hc : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × ℝ => huberLoss h (q.2 * inner ℝ f q.1)) :=
      (continuous_iff_continuousAt.mpr fun z : ℝ => ((huberLoss_props hh_pos).2.1 z).continuousAt).comp
        (continuous_snd.mul (continuous_const.inner continuous_fst))
    rw [MeasureTheory.integral_dirac' _ _ hc.stronglyMeasurable]
    simp [e0, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
  have hL_f0 : expectedLoss P (huberLoss h) f0 = 0 := by
    rw [hL_eq f0]
    have hf00 : f0 0 = h + 1 := by simp [f0, e0]
    rw [hf00]; dsimp only [huberLoss]
    have h1 : ¬ (1 + h < h + 1) := by linarith
    have h2 : |1 - (h + 1)| ≤ h := by rw [show 1 - (h + 1) = -h by ring, abs_neg, abs_of_pos hh_pos]
    rw [if_neg h1, if_pos h2]; ring
  let R : ℝ := (n : ℝ) / (200 * M)
  have hR_pos : 0 < R := by positivity
  let D0 : Fin n → EuclideanSpace ℝ (Fin 1) × ℝ := fun _ => (e0, (1 : ℝ))
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => P)
  let ν := outputPerturbMeasure 1 beta 0
  haveI : MeasureTheory.IsProbabilityMeasure μn := inferInstance
  haveI : MeasureTheory.IsProbabilityMeasure ν := ⟨outputPerturbMeasure_univ 1 hbeta_pos 0⟩
  have hpi_null : μn {D | D ≠ D0} = 0 := by
    have hsub_u : {D : Fin n → EuclideanSpace ℝ (Fin 1) × ℝ | D ≠ D0} ⊆
        ⋃ i : Fin n, {D | D i ≠ (e0, (1 : ℝ))} := by
      intro D hD
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hnot
      exact hD (funext hnot)
    refine MeasureTheory.measure_mono_null hsub_u (MeasureTheory.measure_iUnion_null fun i => ?_)
    have hm : MeasurableSet {q : EuclideanSpace ℝ (Fin 1) × ℝ | q ≠ (e0, (1 : ℝ))} :=
      (isClosed_singleton (x := (e0, (1 : ℝ)))).measurableSet.compl
    have hev : (fun D : Fin n → EuclideanSpace ℝ (Fin 1) × ℝ => D i) ⁻¹'
        {q : EuclideanSpace ℝ (Fin 1) × ℝ | q ≠ (e0, (1 : ℝ))} = {D | D i ≠ (e0, (1 : ℝ))} := rfl
    rw [← hev, ← MeasureTheory.Measure.map_apply (measurable_pi_apply i) hm,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n => P) i).map_eq]
    simp [P]
  let good : Set ((Fin n → EuclideanSpace ℝ (Fin 1) × ℝ) × EuclideanSpace ℝ (Fin 1)) :=
    {q | expectedLoss P (huberLoss h) (alg2Out lam epsp (1 / 4) (huberLoss h) q.1 q.2) ≤
      expectedLoss P (huberLoss h) f0 + epsg}
  have hgood_sub : ∀ b : EuclideanSpace ℝ (Fin 1), ‖b‖ < R → (D0, b) ∉ good := by
    intro b hb hmem
    have hL_le : huberLoss h ((alg2Out lam epsp (1 / 4) (huberLoss h) D0 b) 0) ≤ 1 / 4 := by
      rw [Set.mem_setOf_eq] at hmem; rw [hL_eq, hL_f0, zero_add] at hmem; exact hmem
    obtain ⟨hconv_h, hd1_h, _, _, _⟩ := huberLoss_props hh_pos
    set fp := alg2Out lam epsp (1 / 4) (huberLoss h) D0 b
    have hbij := objPerturb_bijection hn_pos hlam_pos hDelta_nn hasGradientAt_l2Reg
      stronglyConvex_l2Reg hconv_h hd1_h D0 b
    have hfp_map : objPerturbMap lam Delta id
        (fun z => if 1 + h < z then 0 else if |1 - z| ≤ h then -(1 + h - z) / (2 * h) else -1)
        D0 fp = b := by
      obtain ⟨f0', ⟨hm_eq, hm0⟩, hu0⟩ := hbij
      have hex : ∃! f, ∀ w, objPerturbObj lam Delta l2Reg (huberLoss h) D0 b f ≤
          objPerturbObj lam Delta l2Reg (huberLoss h) D0 b w :=
        ⟨f0', hm0, fun y hy => by
          have hg0 := grad_eq_zero_of_isMin
            (objPerturb_hasGradientAt hn_pos lam Delta hasGradientAt_l2Reg hd1_h D0 b y) hy
          have hsub0 := (smul_eq_zero.mp hg0).resolve_left (one_div_ne_zero (Nat.cast_ne_zero.mpr hn_pos.ne'))
          exact hu0 y ⟨(sub_eq_zero.mp hsub0).symm, hy⟩⟩
      have hfp_eq : fp = f0' := by
        dsimp only [fp, alg2Out, objPerturbSol]
        rw [show objPerturbDelta n lam epsp (1 / 4) = Delta from rfl, dif_pos hex]
        exact hex.unique (Classical.choose_spec hex).1 hm0
      rw [hfp_eq]; exact hm_eq
    have hstat := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hfp_map
    have hsingle : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1 := by simp
    simp only [objPerturbMap, id_eq, D0, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, star_trivial,
      e0, hsingle, one_mul, mul_one] at hstat
    have hstat' : (if 1 + h < fp 0 then (0 : ℝ)
        else if |1 - fp 0| ≤ h then -(1 + h - fp 0) / (2 * h) else -1) +
        (lam + Delta) * fp 0 + b 0 / (n : ℝ) = 0 := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      set dh : ℝ := if 1 + h < fp 0 then (0 : ℝ)
        else if |1 - fp 0| ≤ h then -(1 + h - fp 0) / (2 * h) else -1
      have hmul : (-(↑n * lam) * fp 0 - ↑n * dh - ↑n * Delta * fp 0) = b 0 := by
        simpa [nsmul_eq_mul, dh] using hstat
      field_simp [hn_ne]; linarith only [hmul]
    have hsqh_eq : Real.sqrt h = 100 * M := by
      dsimp only [h]; rw [show (10000 : ℝ) * M ^ 2 = (100 * M) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hfp_ge : h + 1 - Real.sqrt h ≤ fp 0 := by
      by_contra hlt
      rw [not_le] at hlt
      dsimp only [huberLoss] at hL_le
      have h1 : ¬ (1 + h < fp 0) := by linarith only [hlt, Real.sqrt_nonneg h]
      rw [if_neg h1] at hL_le
      by_cases h2 : |1 - fp 0| ≤ h
      · rw [if_pos h2] at hL_le
        have hdiff : Real.sqrt h < 1 + h - fp 0 := by linarith only [hlt]
        have hsq : h < (1 + h - fp 0) ^ 2 := by
          have hs := Real.sq_sqrt hh_pos.le
          nlinarith only [hs, hdiff, Real.sqrt_nonneg h]
        have hgt : (1 / 4 : ℝ) < (1 / (4 * h)) * (1 + h - fp 0) ^ 2 := by
          calc (1 / 4 : ℝ) = (1 / (4 * h)) * h := by field_simp [hh_pos.ne']
            _ < (1 / (4 * h)) * (1 + h - fp 0) ^ 2 := mul_lt_mul_of_pos_left hsq (by positivity)
        linarith only [hL_le, hgt]
      · rw [if_neg h2] at hL_le
        have hlow : fp 0 < 1 - h := by
          by_contra hc; rw [not_lt] at hc
          exact h2 (abs_le.mpr ⟨by linarith only [h1], by linarith only [hc]⟩)
        linarith only [hL_le, hlow, hh_ge]
    have hdh_ge : -(1 / (200 * M)) ≤ (if 1 + h < fp 0 then (0 : ℝ)
        else if |1 - fp 0| ≤ h then -(1 + h - fp 0) / (2 * h) else -1) := by
      by_cases h1 : 1 + h < fp 0
      · rw [if_pos h1]; linarith only [show (0 : ℝ) < 1 / (200 * M) by positivity]
      · rw [if_neg h1]
        have h2 : |1 - fp 0| ≤ h := by
          have hsh : Real.sqrt h ≤ 2 * h := by rw [hsqh_eq]; dsimp only [h]; nlinarith only [hM_ge1]
          exact abs_le.mpr ⟨by linarith only [h1], by linarith only [hfp_ge, hsh]⟩
        rw [if_pos h2]
        have hle1 : -Real.sqrt h / (2 * h) ≤ -(1 + h - fp 0) / (2 * h) :=
          div_le_div_of_nonneg_right (by linarith only [hfp_ge]) (by positivity)
        have heq : -Real.sqrt h / (2 * h) = -(1 / (200 * M)) := by
          rw [hsqh_eq]; dsimp only [h]; field_simp [hM_pos.ne']; ring
        linarith only [hle1, heq]
    have hreg_ge : 1 / (50 * M) ≤ (lam + Delta) * fp 0 := by
      have hld : 1 / (32 * M * (h + 1)) ≤ lam + Delta := by linarith only [hDelta_lb]
      have hfp_lo : (99 / 100 : ℝ) * (h + 1) ≤ fp 0 := by
        have hsh : Real.sqrt h ≤ (1 / 100 : ℝ) * (h + 1) := by
          rw [hsqh_eq]; dsimp only [h]; nlinarith only [hM_ge1]
        linarith only [hfp_ge, hsh]
      calc 1 / (50 * M) ≤ (99 / 3200) / M := by
              rw [div_le_div_iff₀ (by positivity) hM_pos]; linarith only [hM_pos]
        _ = (1 / (32 * M * (h + 1))) * ((99 / 100) * (h + 1)) := by
              field_simp [hM_pos.ne', show h + 1 ≠ 0 by linarith]; ring
        _ ≤ (lam + Delta) * fp 0 := mul_le_mul hld hfp_lo (by positivity) (by positivity)
    have hb_ge : -(1 / (200 * M)) ≤ b 0 / (n : ℝ) := by
      have hb0_abs : |b 0| < R := by
        have : |b 0| = ‖b‖ := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
        linarith only [hb, this]
      have hbr : -R ≤ b 0 := by linarith only [(abs_lt.mp hb0_abs).1]
      have hdiv := div_le_div_of_nonneg_right hbr (by positivity : (0 : ℝ) ≤ (n : ℝ))
      have heq : -R / (n : ℝ) = -(1 / (200 * M)) := by
        dsimp only [R]; field_simp [hM_pos.ne', show (n : ℝ) ≠ 0 by positivity]
      linarith only [hdiv, heq]
    have hsum_pos : 0 < 1 / (50 * M) - 1 / (200 * M) - 1 / (200 * M) := by
      have : 1 / (50 * M) - 1 / (200 * M) - 1 / (200 * M) = 1 / (100 * M) := by
        field_simp [hM_pos.ne']; ring
      rw [this]; positivity
    linarith only [hstat', hdh_ge, hreg_ge, hb_ge, hsum_pos]
  have hprob_ub : (μn.prod ν).real good ≤ Real.exp (-beta * R) := by
    rw [MeasureTheory.measureReal_def]
    have hsub : good ⊆ (Set.univ ×ˢ {b : EuclideanSpace ℝ (Fin 1) | R ≤ ‖b‖}) ∪ {q | q.1 ≠ D0} := by
      intro q hq
      by_cases hD : q.1 = D0
      · left; refine ⟨Set.mem_univ _, ?_⟩
        by_contra hlt
        rw [Set.mem_setOf_eq, not_le] at hlt
        rw [show q = (D0, q.2) by ext1; exact hD; rfl] at hq
        exact hgood_sub q.2 hlt hq
      · right; exact hD
    have hzero : (μn.prod ν) {q | q.1 ≠ D0} = 0 := by
      have heq_set : {q : (Fin n → EuclideanSpace ℝ (Fin 1) × ℝ) × EuclideanSpace ℝ (Fin 1) | q.1 ≠ D0} =
          {D | D ≠ D0} ×ˢ Set.univ := by ext q; simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, and_true]
      rw [heq_set, MeasureTheory.Measure.prod_prod, hpi_null, zero_mul]
    have hle_slice : (μn.prod ν) good ≤ ν {b : EuclideanSpace ℝ (Fin 1) | R ≤ ‖b‖} := by
      calc (μn.prod ν) good
          ≤ (μn.prod ν) ((Set.univ ×ˢ {b | R ≤ ‖b‖}) ∪ {q | q.1 ≠ D0}) :=
            MeasureTheory.measure_mono hsub
        _ ≤ (μn.prod ν) (Set.univ ×ˢ {b | R ≤ ‖b‖}) + (μn.prod ν) {q | q.1 ≠ D0} :=
            MeasureTheory.measure_union_le _ _
        _ = ν {b | R ≤ ‖b‖} := by
            rw [hzero, add_zero, MeasureTheory.Measure.prod_prod, MeasureTheory.measure_univ, one_mul]
    have htail := outputPerturbMeasure_one_tail hbeta_pos hR_pos.le
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_slice.trans_eq htail)
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hm
  have hbetaR_gt : (3 : ℝ) < beta * R := by
    rw [hbeta_eq]; dsimp only [R]
    have : epsp / 4 * ((n : ℝ) / (200 * M)) = ((n : ℝ) * epsp) / (800 * M) := by ring
    rw [this, lt_div_iff₀ (by positivity)]
    have hne : 4 * M * (h + 1) * Real.log 4 < (n : ℝ) * epsp := by
      calc 4 * M * (h + 1) * Real.log 4 = (M * t3) * epsp := by
              dsimp only [t3, epsp]; field_simp [hh_pos.ne']; ring
        _ < (n : ℝ) * epsp := mul_lt_mul_of_pos_right hn_gt_M hepsp_pos
    have hlhs : 3 * (800 * M) < 4 * M * (h + 1) * Real.log 4 := by
      have h1 : 2400 < 4 * (h + 1) * Real.log 4 := by nlinarith only [hh_ge, hlog4_gt]
      nlinarith only [h1, hM_pos]
    linarith only [hne, hlhs]
  have hexp_lt : Real.exp (-beta * R) < 1 / 4 := by
    have h1 : 1 + beta * R ≤ Real.exp (beta * R) := by linarith only [Real.add_one_le_exp (beta * R)]
    have h2 : Real.exp (-(beta * R)) ≤ 1 / (1 + beta * R) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith only [hbetaR_gt]) h1
    have h3 : 1 / (1 + beta * R) < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) (by linarith only [hbetaR_gt])
    rw [show -beta * R = -(beta * R) by ring]; linarith only [h2, h3]
  dsimp only [delta] at hres
  linarith only [hres, hprob_ub, hexp_lt]

-- === MODULE: M18_FixRefute10.lean ===
-- Refutation of claim_10: Theorem 5 (thm:ker:priv) as printed (Alg 1 branch, dpPairDef2).

theorem refute_claim_10 : ¬ claim_10 := by
  intro hclaim
  let kbar (ψ : ℝ) : ℝ := if ψ ∈ Set.Icc (-Real.pi) Real.pi then 1 / (2 * Real.pi) else 0
  let kbarMeas : MeasureTheory.Measure ℝ :=
    MeasureTheory.volume.withDensity (fun ψ => ENNReal.ofReal (kbar ψ))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hkbar_nn : ∀ ψ, 0 ≤ kbar ψ := fun ψ => by dsimp only [kbar]; split_ifs <;> positivity
  have hkbar_meas : Measurable kbar :=
    Measurable.ite isClosed_Icc.measurableSet measurable_const measurable_const
  haveI : MeasureTheory.IsProbabilityMeasure kbarMeas := by
    refine ⟨?_⟩
    dsimp only [kbarMeas]
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.Measure.restrict_univ]
    have hcongr : ∫⁻ ψ, ENNReal.ofReal (kbar ψ) =
        ∫⁻ _ψ in Set.Icc (-Real.pi) Real.pi, ENNReal.ofReal (1 / (2 * Real.pi)) := by
      rw [← MeasureTheory.lintegral_indicator isClosed_Icc.measurableSet]
      refine MeasureTheory.lintegral_congr fun ψ => ?_
      dsimp only [kbar]; by_cases h : ψ ∈ Set.Icc (-Real.pi) Real.pi <;> simp [Set.indicator, h]
    rw [hcongr, MeasureTheory.setLIntegral_const, Real.volume_Icc,
      show Real.pi - -Real.pi = 2 * Real.pi by ring, ← ENNReal.ofReal_mul (by positivity)]
    have : 1 / (2 * Real.pi) * (2 * Real.pi) = 1 := by field_simp [hpi.ne']
    rw [this, ENNReal.ofReal_one]
  let k (x x' : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2) * Real.cos (x 0 - x' 0)
  let φ (x : EuclideanSpace ℝ (Fin 1)) (ψ : ℝ) : ℝ := Real.cos (x 0 + ψ)
  have hk_int : ∀ x x', k x x' = ∫ ψ, φ x ψ * φ x' ψ ∂kbarMeas :=
    fun x x' => cos_phase_kernel_eq x x'
  have hk_pd : ∀ (m : ℕ) (xs : Fin m → EuclideanSpace ℝ (Fin 1)) (cs : Fin m → ℝ),
      0 ≤ ∑ i : Fin m, ∑ j : Fin m, cs i * cs j * k (xs i) (xs j) :=
    fun m xs cs => cos_phase_kernel_pd m xs cs
  -- Shifted logistic loss: loss(z) = log(1 + exp(10 - z))
  let loss (z : ℝ) : ℝ := lrLoss (z - 10)
  let dloss (z : ℝ) : ℝ := -1 / (1 + Real.exp (z - 10))
  obtain ⟨hconv, hd1, hd2, hlr_l1, _, hlr_nn⟩ := shifted_lrLoss_props
  let D : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ := fun _ => (0, 1)
  let D' : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ := fun _ => (0, -1)
  have hdp := (hclaim 1 1 1 Nat.one_pos Nat.one_pos Nat.one_pos 1 1 1
    one_pos one_pos one_pos ℝ kbarMeas kbar k φ
    ⟨1 / (2 * Real.pi), fun ψ => ⟨hkbar_nn ψ, by dsimp only [kbar]; split_ifs; exact le_rfl; positivity⟩⟩
    (fun x x' h => by dsimp only [k]; congr 2; simp)
    hk_pd hk_int
    (fun x ψ _ => Real.abs_cos_le_one _)
    (fun x => Real.continuous_cos.measurable.comp (measurable_const.add measurable_id))
    loss dloss hlr_nn hconv hd1 hlr_l1
    D D' (fun _ => ⟨by simp [D], Or.inl rfl⟩) (fun _ => ⟨by simp [D'], Or.inr rfl⟩)
    ⟨0, fun i hi => (hi (Subsingleton.elim i 0)).elim⟩).1
  -- Test on measurable event S = {(f, θ) | |θ 0| ≤ 0.1 ∧ f 0 ≥ 1.5}
  let S : Set (EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ)) :=
    {p | |p.2 0| ≤ 0.1 ∧ 1.5 ≤ p.1 0}
  have hS_meas : MeasurableSet S :=
    ((isClosed_le (continuous_abs.comp ((continuous_apply 0).comp continuous_snd)) continuous_const).inter
      (isClosed_le continuous_const ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst))).measurableSet
  -- Evaluate both sides via bind_apply
  let piK := MeasureTheory.Measure.pi (fun _ : Fin 1 => kbarMeas)
  haveI : MeasureTheory.IsProbabilityMeasure piK := inferInstance
  have hbeta_eq : ((1 : ℕ) : ℝ) * (1 : ℝ) * (1 : ℝ) / 2 = (1 / 2 : ℝ) := by norm_num
  have hbind_eq : ∀ (E : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ),
      alg3Alg1JointMeasure 1 1 l2Reg loss φ kbarMeas E S =
        ∫⁻ θ, outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ E))
          {f | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} ∂piK := by
    intro E
    have hm_sol : Measurable (fun θ : Fin 1 → ℝ => ermSol 1 l2Reg loss (alg3Dataset φ θ E)) := by
      have hm_ds : Measurable (fun θ : Fin 1 → ℝ => alg3Dataset φ θ E) := by
        refine measurable_pi_iff.mpr fun i => ?_
        refine Measurable.prodMk ?_ measurable_const
        dsimp only [alg3Feature]
        have hvec_eq : (fun θ : Fin 1 → ℝ =>
            Real.sqrt (2 / ((1 : ℕ) : ℝ)) • WithLp.toLp 2 (fun j : Fin 1 => φ (E i).1 (θ j))) =
          fun θ => Real.sqrt (2 / ((1 : ℕ) : ℝ)) •
            (Real.cos ((E i).1 0 + θ 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
          ext θ j; fin_cases j; simp [φ]
        rw [hvec_eq]
        have hc1 : Continuous (fun θ : Fin 1 → ℝ => Real.cos ((E i).1 0 + θ 0)) :=
          Real.continuous_cos.comp (continuous_const.add (continuous_apply (0 : Fin 1)))
        have hc : Continuous (fun θ : Fin 1 → ℝ =>
            Real.sqrt (2 / ((1 : ℕ) : ℝ)) •
              (Real.cos ((E i).1 0 + θ 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :=
          (hc1.smul continuous_const).const_smul (Real.sqrt (2 / ((1 : ℕ) : ℝ)))
        exact hc.measurable
      exact (ermSol_continuous_l2 Nat.one_pos one_pos hconv hd1
        (continuous_iff_continuousAt.mpr fun z => (hd2 z).continuousAt)).measurable.comp hm_ds
    have hm_kern : Measurable (fun θ : Fin 1 → ℝ =>
        (outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ E))).map
          (fun f => (f, θ))) := by
      refine MeasureTheory.Measure.measurable_of_measurable_coe _ fun T hT => ?_
      have hrew : (fun θ : Fin 1 → ℝ =>
          ((outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ E))).map
            (fun f => (f, θ))) T) =
        fun θ => ∫⁻ f, ENNReal.ofReal (outputPerturbDensity 1 (1 / 2)
          (f - ermSol 1 l2Reg loss (alg3Dataset φ θ E))) *
          T.indicator (fun _ => (1 : ENNReal)) (f, θ) ∂MeasureTheory.volume := by
        ext θ
        have hmpair : Measurable (fun f : EuclideanSpace ℝ (Fin 1) => (f, θ)) :=
          measurable_id.prodMk measurable_const
        rw [MeasureTheory.Measure.map_apply hmpair hT]
        dsimp only [outputPerturbMeasure]
        rw [MeasureTheory.withDensity_apply _ (hmpair hT),
          ← MeasureTheory.lintegral_indicator (hmpair hT)]
        refine MeasureTheory.lintegral_congr fun f => ?_
        by_cases hf : (f, θ) ∈ T <;> simp [Set.indicator, hf]
      rw [hrew]
      have hm_joint : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × (Fin 1 → ℝ) =>
          ENNReal.ofReal (outputPerturbDensity 1 (1 / 2)
            (p.1 - ermSol 1 l2Reg loss (alg3Dataset φ p.2 E))) *
            T.indicator (fun _ => (1 : ENNReal)) p) :=
        (ENNReal.measurable_ofReal.comp (by
          dsimp only [outputPerturbDensity]
          exact measurable_const.mul (Real.continuous_exp.measurable.comp
            (measurable_const.mul (continuous_norm.measurable.comp
              (measurable_fst.sub (hm_sol.comp measurable_snd))))))).mul
          (measurable_const.indicator hT)
      exact hm_joint.lintegral_prod_left'
    dsimp only [alg3Alg1JointMeasure]
    rw [hbeta_eq, MeasureTheory.Measure.bind_apply hS_meas hm_kern.aemeasurable]
    refine MeasureTheory.lintegral_congr fun θ => ?_
    have hmpair : Measurable (fun f : EuclideanSpace ℝ (Fin 1) => (f, θ)) :=
      measurable_id.prodMk measurable_const
    rw [MeasureTheory.Measure.map_apply hmpair hS_meas]
    rfl
  -- For |θ 0| ≤ 0.1: v = sqrt(2) * cos(θ 0) >= 1.4, so f1 >= 1.3 and f2 <= -1.3!
  have hsol_est : ∀ θ : Fin 1 → ℝ, |θ 0| ≤ 0.1 →
      1.3 ≤ (ermSol 1 l2Reg loss (alg3Dataset φ θ D)) 0 ∧
      (ermSol 1 l2Reg loss (alg3Dataset φ θ D')) 0 ≤ -1.3 := by
    intro θ hθ
    have hcos_ge : 0.99 ≤ Real.cos (θ 0) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := θ 0)
      have hsq : (θ 0) ^ 2 ≤ 0.01 := by nlinarith [abs_nonneg (θ 0), sq_abs (θ 0)]
      linarith
    have hsq2 : (1.41 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hv_eq : (alg3Dataset φ θ D 0).1 0 = Real.sqrt 2 * Real.cos (θ 0) := by
      simp [alg3Dataset, alg3Feature, φ, D]
    have hv_ge : 1.39 ≤ (alg3Dataset φ θ D 0).1 0 := by rw [hv_eq]; nlinarith
    have hv_le : (alg3Dataset φ θ D 0).1 0 ≤ 1.5 := by
      rw [hv_eq]
      have hs : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_iff]; norm_num
      nlinarith [Real.cos_le_one (θ 0), hcos_ge]
    set v := (alg3Dataset φ θ D 0).1 0
    have hstat : ∀ (y : ℝ) (fStar : EuclideanSpace ℝ (Fin 1)),
        (∀ w, ermObj 1 l2Reg loss (fun _ : Fin 1 => ((alg3Dataset φ θ D 0).1, y)) fStar ≤
          ermObj 1 l2Reg loss (fun _ : Fin 1 => ((alg3Dataset φ θ D 0).1, y)) w) →
        fStar 0 = y * v / (1 + Real.exp (y * v * fStar 0 - 10)) := by
      intro y fStar hm
      have hg0 := grad_eq_zero_of_isMin
        (ermObj_hasGradientAt 1 hasGradientAt_l2Reg hd1 (fun _ : Fin 1 => ((alg3Dataset φ θ D 0).1, y)) fStar) hm
      have hc0 := congrFun (congrArg WithLp.ofLp hg0) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Nat.cast_one, one_div, inv_one,
        one_mul, Fin.sum_univ_one, PiLp.zero_apply, dloss] at hc0
      have hin : inner ℝ fStar (alg3Dataset φ θ D 0).1 = fStar 0 * v := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, v, mul_comm]
      rw [hin] at hc0
      have he : 0 < 1 + Real.exp (y * v * fStar 0 - 10) := by positivity
      have harg : y * (fStar 0 * v) - 10 = y * v * fStar 0 - 10 := by ring
      rw [harg] at hc0
      linarith [show y * (-1 / (1 + Real.exp (y * v * fStar 0 - 10))) * v =
        -(y * v / (1 + Real.exp (y * v * fStar 0 - 10))) by ring]
    have hmin1 : ∀ w, ermObj 1 l2Reg loss (alg3Dataset φ θ D) (ermSol 1 l2Reg loss (alg3Dataset φ θ D)) ≤
        ermObj 1 l2Reg loss (alg3Dataset φ θ D) w := by
      have hex := stronglyConvex_existsUnique_min one_pos
        (fun f => ermObj_hasGradientAt 1 hasGradientAt_l2Reg hd1 (alg3Dataset φ θ D) f)
        (ermObj_stronglyConvex one_pos stronglyConvex_l2Reg hconv (alg3Dataset φ θ D))
      dsimp only [ermSol]; rw [dif_pos hex]; exact (Classical.choose_spec hex).1
    have hmin2 : ∀ w, ermObj 1 l2Reg loss (alg3Dataset φ θ D') (ermSol 1 l2Reg loss (alg3Dataset φ θ D')) ≤
        ermObj 1 l2Reg loss (alg3Dataset φ θ D') w := by
      have hex := stronglyConvex_existsUnique_min one_pos
        (fun f => ermObj_hasGradientAt 1 hasGradientAt_l2Reg hd1 (alg3Dataset φ θ D') f)
        (ermObj_stronglyConvex one_pos stronglyConvex_l2Reg hconv (alg3Dataset φ θ D'))
      dsimp only [ermSol]; rw [dif_pos hex]; exact (Classical.choose_spec hex).1
    have hD_eq : alg3Dataset φ θ D = fun _ : Fin 1 => ((alg3Dataset φ θ D 0).1, (1 : ℝ)) := by
      funext i; fin_cases i; rfl
    have hD'_eq : alg3Dataset φ θ D' = fun _ : Fin 1 => ((alg3Dataset φ θ D 0).1, (-1 : ℝ)) := by
      funext i; fin_cases i; simp [alg3Dataset, D, D']
    have hs1 := hstat 1 _ (hD_eq ▸ hmin1)
    have hs2 := hstat (-1) _ (hD'_eq ▸ hmin2)
    rw [← hD_eq] at hs1
    rw [← hD'_eq] at hs2
    have hf1_le : (ermSol 1 l2Reg loss (alg3Dataset φ θ D)) 0 ≤ v := by
      rw [hs1, one_mul, div_le_iff₀ (by positivity)]
      nlinarith [Real.exp_pos (v * (ermSol 1 l2Reg loss (alg3Dataset φ θ D)) 0 - 10)]
    have hf2_ge : -v ≤ (ermSol 1 l2Reg loss (alg3Dataset φ θ D')) 0 := by
      rw [hs2, neg_one_mul, le_div_iff₀ (by positivity)]
      nlinarith [Real.exp_pos (-v * (ermSol 1 l2Reg loss (alg3Dataset φ θ D')) 0 - 10)]
    have hexp_small : Real.exp (-7) < 0.01 := by
      have h1 : Real.exp 7 > 100 := by
        have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h7 : (2 : ℝ) ^ 7 < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at h7; norm_num at h7; linarith
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    refine ⟨?_, ?_⟩
    · rw [hs1, one_mul]
      have he_le : Real.exp (v * (ermSol 1 l2Reg loss (alg3Dataset φ θ D)) 0 - 10) ≤ 0.01 := by
        refine (Real.exp_le_exp.mpr ?_).trans hexp_small.le
        nlinarith
      rw [le_div_iff₀ (by positivity)]; nlinarith
    · rw [hs2, neg_one_mul]
      have he_le : Real.exp (-v * (ermSol 1 l2Reg loss (alg3Dataset φ θ D')) 0 - 10) ≤ 0.01 := by
        refine (Real.exp_le_exp.mpr ?_).trans hexp_small.le
        nlinarith
      rw [div_le_iff₀ (by positivity)]; nlinarith
  -- For every |θ 0| ≤ 0.1, P_f1(f_0 ≥ 1.5) ≥ exp(1.3) * P_f2(f_0 ≥ 1.5)!
  have hpointwise : ∀ θ : Fin 1 → ℝ,
      ENNReal.ofReal (Real.exp 1.3) *
        outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ D'))
          {f | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} ≤
      outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ D))
        {f | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} := by
    intro θ
    by_cases hθ : |θ 0| ≤ 0.1
    · obtain ⟨hf1, hf2⟩ := hsol_est θ hθ
      set f1 := ermSol 1 l2Reg loss (alg3Dataset φ θ D)
      set f2 := ermSol 1 l2Reg loss (alg3Dataset φ θ D')
      have hset : {f : EuclideanSpace ℝ (Fin 1) | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} = {f | 1.5 ≤ f 0} := by
        ext f; simp [hθ]
      rw [hset]
      have hS0 : MeasurableSet {f : EuclideanSpace ℝ (Fin 1) | 1.5 ≤ f 0} :=
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).measurableSet
      dsimp only [outputPerturbMeasure]
      rw [MeasureTheory.withDensity_apply _ hS0, MeasureTheory.withDensity_apply _ hS0,
        ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine MeasureTheory.setLIntegral_mono_ae' hS0 (Filter.Eventually.of_forall fun f hf => ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [outputPerturbDensity]
      have hnorm1 : ‖f - f1‖ = f 0 - f1 0 := by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_one]
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]
        change 0 ≤ f 0 - f1 0
        -- wait: f1 0 could be <= 1.5, check! f1 0 <= v <= 1.5!
        have hab := cos_phase_erm_abs_le θ hθ 1 (Or.inl rfl)
        linarith [(abs_le.mp hab).2, Set.mem_setOf.mp hf]
      have hnorm2 : ‖f - f2‖ = f 0 - f2 0 := by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_one]
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith [Set.mem_setOf.mp hf])]
      rw [hnorm1, hnorm2]
      have halpha_pos := outputPerturbAlpha_pos 1 (by norm_num : (0 : ℝ) < 1 / 2)
      rw [show Real.exp 1.3 * (1 / outputPerturbAlpha 1 (1 / 2) * Real.exp (-(1 / 2) * (f 0 - f2 0))) =
          1 / outputPerturbAlpha 1 (1 / 2) * Real.exp (1.3 + -(1 / 2) * (f 0 - f2 0)) by
        rw [Real.exp_add]; ring]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (one_div_nonneg.mpr halpha_pos.le)
    · have hemp : {f : EuclideanSpace ℝ (Fin 1) | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} = ∅ := by
        ext f; simp [hθ]
      simp [hemp]
  have hlow_int : ENNReal.ofReal (Real.exp 1.3) *
        ∫⁻ θ, outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ D'))
          {f | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} ∂piK ≤
      ∫⁻ θ, outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ D))
        {f | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} ∂piK := by
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact MeasureTheory.lintegral_mono hpointwise
  -- Show RHS integral I2 is strictly positive and finite (<= 1)
  set I2 := ∫⁻ θ, outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ D'))
    {f | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} ∂piK
  have hI2_lt_top : I2 ≠ ⊤ := by
    have hle1 : I2 ≤ 1 := by
      calc I2 ≤ ∫⁻ _θ, (1 : ENNReal) ∂piK := MeasureTheory.lintegral_mono fun θ => by
              calc outputPerturbMeasure 1 (1 / 2) _ _ ≤ outputPerturbMeasure 1 (1 / 2) _ Set.univ :=
                    MeasureTheory.measure_mono (Set.subset_univ _)
                _ = 1 := outputPerturbMeasure_univ 1 (by norm_num) _
        _ = 1 := by simp [MeasureTheory.lintegral_const, MeasureTheory.measure_univ]
    exact (lt_of_le_of_lt hle1 ENNReal.one_lt_top).ne
  have hI2_pos : 0 < I2 := by
    have hbox_pos : 0 < piK {θ : Fin 1 → ℝ | |θ 0| ≤ 0.1} := by
      have hpre : {θ : Fin 1 → ℝ | |θ 0| ≤ 0.1} = Set.univ.pi (fun _ : Fin 1 => Set.Icc (-0.1 : ℝ) 0.1) := by
        ext θ; simp only [Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc, Fin.forall_fin_one, abs_le]
      rw [hpre, MeasureTheory.Measure.pi_pi, Fin.prod_univ_one]
      dsimp only [kbarMeas]
      rw [MeasureTheory.withDensity_apply _ isClosed_Icc.measurableSet]
      have hsub : Set.Icc (-0.1 : ℝ) 0.1 ⊆ Set.Icc (-Real.pi) Real.pi := by
        intro x ⟨a, b⟩; exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      have hcongr : ∫⁻ ψ in Set.Icc (-0.1 : ℝ) 0.1, ENNReal.ofReal (kbar ψ) =
          ∫⁻ _ψ in Set.Icc (-0.1 : ℝ) 0.1, ENNReal.ofReal (1 / (2 * Real.pi)) :=
        MeasureTheory.setLIntegral_congr_fun isClosed_Icc.measurableSet fun ψ hψ => by
          dsimp only [kbar]; rw [if_pos (hsub hψ)]
      rw [hcongr, MeasureTheory.setLIntegral_const, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have hfloor : ∃ c0 : ENNReal, 0 < c0 ∧ ∀ θ : Fin 1 → ℝ, |θ 0| ≤ 0.1 →
        c0 ≤ outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ D'))
          {f | 1.5 ≤ f 0} := by
      let c0 : ENNReal := outputPerturbMeasure 1 (1 / 2) (WithLp.toLp 2 (fun _ : Fin 1 => (-1.5 : ℝ)))
        {f | 1.5 ≤ f 0}
      refine ⟨c0, ?_, fun θ hθ => ?_⟩
      · have hS0 : MeasurableSet {f : EuclideanSpace ℝ (Fin 1) | 1.5 ≤ f 0} :=
          (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).measurableSet
        dsimp only [c0, outputPerturbMeasure]
        rw [MeasureTheory.withDensity_apply _ hS0]
        have hsub : Metric.ball (WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ))) 0.5 ⊆
            {f : EuclideanSpace ℝ (Fin 1) | 1.5 ≤ f 0} := by
          intro f hf
          rw [Metric.mem_ball, dist_eq_norm] at hf
          have hcoord : |f.ofLp 0 - 2| ≤ ‖f - WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ))‖ := by
            rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
          change 1.5 ≤ f.ofLp 0
          linarith only [(abs_le.mp (hcoord.trans hf.le)).1]
        have halpha_pos := outputPerturbAlpha_pos 1 (by norm_num : (0 : ℝ) < 1 / 2)
        have hlow : ENNReal.ofReal (1 / outputPerturbAlpha 1 (1 / 2) * Real.exp (-2)) *
              MeasureTheory.volume (Metric.ball (WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ))) 0.5) ≤
            ∫⁻ f in {f | 1.5 ≤ f 0}, ENNReal.ofReal (outputPerturbDensity 1 (1 / 2)
              (f - WithLp.toLp 2 (fun _ : Fin 1 => (-1.5 : ℝ)))) := by
          calc _ = ∫⁻ _f in Metric.ball (WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ))) 0.5,
                  ENNReal.ofReal (1 / outputPerturbAlpha 1 (1 / 2) * Real.exp (-2)) := by
                  rw [MeasureTheory.setLIntegral_const]
            _ ≤ ∫⁻ f in Metric.ball (WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ))) 0.5,
                  ENNReal.ofReal (outputPerturbDensity 1 (1 / 2)
                    (f - WithLp.toLp 2 (fun _ : Fin 1 => (-1.5 : ℝ)))) := by
                  refine MeasureTheory.setLIntegral_mono_ae' measurableSet_ball
                    (Filter.Eventually.of_forall fun f hf => ?_)
                  apply ENNReal.ofReal_le_ofReal; dsimp only [outputPerturbDensity]
                  apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr halpha_pos.le)
                  apply Real.exp_le_exp.mpr
                  rw [Metric.mem_ball, dist_eq_norm] at hf
                  have hcoord : |f 0 - 2| ≤ 0.5 := by
                    have h1 : |f 0 - 2| ≤ ‖f - WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ))‖ := by
                      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
                    linarith
                  have hn : ‖f - WithLp.toLp 2 (fun _ : Fin 1 => (-1.5 : ℝ))‖ ≤ 4 := by
                    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_one]
                    rw [Real.sqrt_sq_eq_abs, abs_le]; constructor <;> linarith [(abs_le.mp hcoord).1, (abs_le.mp hcoord).2]
                  linarith
            _ ≤ _ := MeasureTheory.lintegral_mono_set hsub
        exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          (Metric.measure_ball_pos _ _ (by norm_num)).ne') hlow
      · have hS0 : MeasurableSet {f : EuclideanSpace ℝ (Fin 1) | 1.5 ≤ f 0} :=
          (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).measurableSet
        set f2 := ermSol 1 l2Reg loss (alg3Dataset φ θ D')
        have hf2_ge : -1.5 ≤ f2 0 :=
          (abs_le.mp (cos_phase_erm_abs_le θ hθ (-1) (Or.inr rfl))).1
        dsimp only [c0, outputPerturbMeasure]
        rw [MeasureTheory.withDensity_apply _ hS0, MeasureTheory.withDensity_apply _ hS0]
        refine MeasureTheory.setLIntegral_mono_ae' hS0 (Filter.Eventually.of_forall fun f hf => ?_)
        apply ENNReal.ofReal_le_ofReal; dsimp only [outputPerturbDensity]
        apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (outputPerturbAlpha_pos 1 (by norm_num)).le)
        apply Real.exp_le_exp.mpr
        have h1 : ‖f - f2‖ = f 0 - f2 0 := by
          rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_one]
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith [Set.mem_setOf.mp hf, (hsol_est θ hθ).2])]
        have h2 : ‖f - WithLp.toLp 2 (fun _ : Fin 1 => (-1.5 : ℝ))‖ = f 0 + 1.5 := by
          rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_one]
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith [Set.mem_setOf.mp hf])]
        rw [h1, h2]; linarith
    obtain ⟨c0, hc0_pos, hc0_le⟩ := hfloor
    have hlow : c0 * piK {θ : Fin 1 → ℝ | |θ 0| ≤ 0.1} ≤ I2 := by
      calc c0 * piK {θ : Fin 1 → ℝ | |θ 0| ≤ 0.1}
          = ∫⁻ _θ in {θ : Fin 1 → ℝ | |θ 0| ≤ 0.1}, c0 ∂piK := (MeasureTheory.setLIntegral_const _ _).symm
        _ ≤ ∫⁻ θ in {θ : Fin 1 → ℝ | |θ 0| ≤ 0.1},
              outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ D'))
                {f | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} ∂piK := by
            refine MeasureTheory.setLIntegral_mono_ae'
              (isClosed_le (continuous_abs.comp (continuous_apply 0)) continuous_const).measurableSet
              (Filter.Eventually.of_forall fun θ hθ => ?_)
            have hset : {f : EuclideanSpace ℝ (Fin 1) | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} = {f | 1.5 ≤ f 0} := by
              ext f; exact ⟨fun h => h.2, fun h => ⟨hθ, h⟩⟩
            rw [hset]; exact hc0_le θ hθ
        _ ≤ I2 := MeasureTheory.setLIntegral_le_lintegral _ _
    exact lt_of_lt_of_le (ENNReal.mul_pos hc0_pos.ne' hbox_pos.ne') hlow
  have hup : (∫⁻ θ, outputPerturbMeasure 1 (1 / 2) (ermSol 1 l2Reg loss (alg3Dataset φ θ D))
        {f | |θ 0| ≤ 0.1 ∧ 1.5 ≤ f 0} ∂piK) ≤ ENNReal.ofReal (Real.exp 1) * I2 := by
    have hh := (hdp S hS_meas).1 (by rw [hbind_eq D']; exact hI2_pos.ne')
    rw [hbind_eq D, hbind_eq D'] at hh
    exact (ENNReal.div_le_iff_le_mul (Or.inl hI2_pos.ne') (Or.inl hI2_lt_top)).mp hh
  have hcontra : ENNReal.ofReal (Real.exp 1.3) * I2 ≤ ENNReal.ofReal (Real.exp 1) * I2 :=
    hlow_int.trans hup
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI2_lt_top) hcontra
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr
  have hI2_rpos : 0 < I2.toReal := ENNReal.toReal_pos hI2_pos.ne' hI2_lt_top
  have hexp_le : Real.exp 1.3 ≤ Real.exp 1 := le_of_mul_le_mul_right hr hI2_rpos
  have : (1.3 : ℝ) ≤ 1 := Real.exp_le_exp.mp hexp_le
  norm_num at this

end Audit.A9181
