import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8198

open BigOperators

-- Full-paper formalisation and proof package for arXiv:1005.2613:
-- Candes, Eldar, Needell, Randall (2010),
-- Compressed Sensing with Coherent and Redundant Dictionaries.
--
-- Inventory of numbered Theorem / Lemma environments:
--   claim_1 : Theorem 1.2 (thm:Gauss)    - proved (Gaussian D-RIP + Theorem 1.4)
--   claim_2 : Theorem 1.4 (thm:main)     - proved [main] (corrected M = s polarization proof)
--   claim_3 : Lemma 2.1   (cone)         - proved
--   claim_4 : Lemma 2.2   (thirteen)     - proved
--   claim_5 : Lemma 2.3   (Ah)           - proved
--   claim_6 : Lemma 2.4   (sixteen)      - proved
--   claim_7 : Lemma 2.5   (side)         - proved
--   claim_8 : Lemma 2.6   (lem)          - proved
-- Skipped: none.

-- ============================================================================
-- Part 1: Core Definitions (Sections 1 and 2 of arXiv:1005.2613)
-- ============================================================================

/-- Matrix-vector multiplication on Euclidean spaces. -/
noncomputable def applyMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (M.mulVec x.ofLp)

/-- Standard l1 norm on R^d. -/
def l1Norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, |x i|

/-- s-sparsity: at most s nonzero coordinates. -/
def isSparse {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (s : ℕ) : Prop :=
  (Finset.univ.filter (fun i : Fin d => x i ≠ 0)).card ≤ s

/-- Best s-sparse approximation in l2 norm (equation 1.2 / eq:xs). -/
def isBestSparseApprox {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (s : ℕ)
    (xs : EuclideanSpace ℝ (Fin d)) : Prop :=
  isSparse xs s ∧
  ∀ x_tilde : EuclideanSpace ℝ (Fin d), isSparse x_tilde s →
    ‖x - xs‖ ≤ ‖x - x_tilde‖

/-- Parseval tight frame: D * D^T = I_n (so D^T is an isometry). -/
def isTightFrame {n d : ℕ} (D : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  D * D.transpose = 1

/-- Coordinate projection onto a subset T of Fin d. -/
noncomputable def projCoords {d : ℕ} (T : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => if i ∈ T then x i else 0)

/-- The union Sigma_s of subspaces spanned by subsets of at most s columns of D. -/
def inSigma {n d : ℕ} (D : Matrix (Fin n) (Fin d) ℝ) (s : ℕ)
    (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ x : EuclideanSpace ℝ (Fin d), isSparse x s ∧ v = applyMat D x

/-- Restricted isometry property adapted to D (Definition 1.3, D-RIP). -/
def hasDRIP {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin d) ℝ) (s : ℕ) (delta : ℝ) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin n), inSigma D s v →
    (1 - delta) * ‖v‖ ^ 2 ≤ ‖applyMat A v‖ ^ 2 ∧
    ‖applyMat A v‖ ^ 2 ≤ (1 + delta) * ‖v‖ ^ 2

/-- Solution to the l1-analysis convex program (P_1). -/
def isP1Minimizer {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (eps : ℝ) (f_hat : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖applyMat A f_hat - y‖ ≤ eps ∧
  ∀ f_tilde : EuclideanSpace ℝ (Fin n),
    ‖applyMat A f_tilde - y‖ ≤ eps →
    l1Norm (applyMat D.transpose f_hat) ≤ l1Norm (applyMat D.transpose f_tilde)

/-- T0 selects min(s, d) largest coordinates of x in magnitude. -/
def isTopK {d : ℕ} (T0 : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (s : ℕ) : Prop :=
  T0.card = min s d ∧ ∀ i ∈ T0, ∀ j ∉ T0, |x j| ≤ |x i|

/-- Partition of T0^c into blocks T_1, T_2, ... of size at most M in decreasing |x|. -/
def isTailPartition {d : ℕ} (T0 : Finset (Fin d)) (T : ℕ → Finset (Fin d))
    (M : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ j : ℕ, 1 ≤ j → Disjoint T0 (T j)) ∧
  (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i ≠ j → Disjoint (T i) (T j)) ∧
  (∀ k : Fin d, k ∉ T0 → ∃ j : ℕ, 1 ≤ j ∧ k ∈ T j) ∧
  (∀ j : ℕ, 1 ≤ j → (T j).card ≤ M) ∧
  (∀ j : ℕ, 1 ≤ j → (T (j + 1)).Nonempty → (T j).card = M) ∧
  (∀ j : ℕ, 1 ≤ j → ∀ a ∈ T j, ∀ b ∈ T (j + 1), |x b| ≤ |x a|)

/-- Random m x n matrix with i.i.d. N(0, 1/m) entries. -/
def isGaussianMatrix {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {m n : ℕ} (A : Ω → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ i j, Measurable (fun ω => A ω i j)) ∧
  (∀ i j, MeasureTheory.Measure.map (fun ω => A ω i j) P =
    ProbabilityTheory.gaussianReal 0 (1 / (m : NNReal))) ∧
  ProbabilityTheory.iIndepFun (fun p : Fin m × Fin n => fun ω => A ω p.1 p.2) P

-- ============================================================================
-- Part 2: Claim Definitions (all 8 numbered theorems and lemmas)
-- ============================================================================

/-- Theorem 1.2 (thm:Gauss): Recovery with an m x n i.i.d. N(0, 1/m) Gaussian matrix. -/
def claim_1 : Prop :=
  ∃ C0 C1 C2 c1 c2 : ℝ, 0 < C0 ∧ 0 < C1 ∧ 0 < C2 ∧ 0 < c1 ∧ 0 < c2 ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure P]
      (n d m s : ℕ), 0 < s → s ≤ d →
        (m : ℝ) ≥ c1 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) →
        ∀ (D : Matrix (Fin n) (Fin d) ℝ) (A : Ω → Matrix (Fin m) (Fin n) ℝ),
          isTightFrame D →
          isGaussianMatrix P A →
          ∃ E : Set Ω, MeasurableSet E ∧
            1 - C2 * Real.exp (-c2 * (m : ℝ)) ≤ P.real E ∧
            ∀ ω ∈ E,
              ∀ (f : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m))
                (eps : ℝ) (f_hat : EuclideanSpace ℝ (Fin n))
                (fs : EuclideanSpace ℝ (Fin d)),
                0 ≤ eps →
                ‖z‖ ≤ eps →
                isP1Minimizer (A ω) D (applyMat (A ω) f + z) eps f_hat →
                isBestSparseApprox (applyMat D.transpose f) s fs →
                ‖f_hat - f‖ ≤ C0 * eps +
                  C1 * l1Norm (applyMat D.transpose f - fs) / Real.sqrt s

/-- Theorem 1.4 (thm:main): Main l1-analysis recovery guarantee under D-RIP. -/
def claim_2 : Prop :=
  ∀ (delta : ℝ), 0 ≤ delta → delta < 8 / 100 →
    ∃ C0 C1 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧
      ∀ (n d m s : ℕ), 0 < s →
        ∀ (D : Matrix (Fin n) (Fin d) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
          (f : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m))
          (eps : ℝ) (f_hat : EuclideanSpace ℝ (Fin n))
          (fs : EuclideanSpace ℝ (Fin d)),
          isTightFrame D →
          hasDRIP A D (2 * s) delta →
          0 ≤ eps →
          ‖z‖ ≤ eps →
          isP1Minimizer A D (applyMat A f + z) eps f_hat →
          isBestSparseApprox (applyMat D.transpose f) s fs →
          ‖f_hat - f‖ ≤ C0 * eps +
            C1 * l1Norm (applyMat D.transpose f - fs) / Real.sqrt s

/-- Lemma 2.1 (cone): Cone constraint on D^* h. -/
def claim_3 : Prop :=
  ∀ (n d m s : ℕ), 0 < s →
    ∀ (D : Matrix (Fin n) (Fin d) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
      (f : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m))
      (eps : ℝ) (f_hat : EuclideanSpace ℝ (Fin n)) (T0 : Finset (Fin d)),
      isTightFrame D →
      0 ≤ eps →
      ‖z‖ ≤ eps →
      isP1Minimizer A D (applyMat A f + z) eps f_hat →
      isTopK T0 (applyMat D.transpose f) s →
      let h := f - f_hat
      l1Norm (projCoords T0ᶜ (applyMat D.transpose h)) ≤
        2 * l1Norm (projCoords T0ᶜ (applyMat D.transpose f)) +
        l1Norm (projCoords T0 (applyMat D.transpose h))

/-- Lemma 2.2 (thirteen): Bounding the tail sum of D_{T_j}^* h. -/
def claim_4 : Prop :=
  ∀ (n d m s M : ℕ), 0 < s → 0 < M →
    ∀ (D : Matrix (Fin n) (Fin d) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
      (f : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m))
      (eps : ℝ) (f_hat : EuclideanSpace ℝ (Fin n))
      (T0 : Finset (Fin d)) (T : ℕ → Finset (Fin d)),
      isTightFrame D →
      0 ≤ eps →
      ‖z‖ ≤ eps →
      isP1Minimizer A D (applyMat A f + z) eps f_hat →
      isTopK T0 (applyMat D.transpose f) s →
      let h := f - f_hat
      isTailPartition T0 T M (applyMat D.transpose h) →
      let rho := (s : ℝ) / (M : ℝ)
      let eta := 2 * l1Norm (projCoords T0ᶜ (applyMat D.transpose f)) / Real.sqrt s
      (∑' j : ℕ, if 2 ≤ j then ‖projCoords (T j) (applyMat D.transpose h)‖ else 0) ≤
        Real.sqrt rho * (‖projCoords T0 (applyMat D.transpose h)‖ + eta)

/-- Lemma 2.3 (Ah): Tube constraint on A h. -/
def claim_5 : Prop :=
  ∀ (n d m : ℕ)
    (D : Matrix (Fin n) (Fin d) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m))
    (eps : ℝ) (f_hat : EuclideanSpace ℝ (Fin n)),
    0 ≤ eps →
    ‖z‖ ≤ eps →
    isP1Minimizer A D (applyMat A f + z) eps f_hat →
    ‖applyMat A (f - f_hat)‖ ≤ 2 * eps

/-- Lemma 2.4 (sixteen): Consequence of D-RIP. -/
def claim_6 : Prop :=
  ∀ (n d m s M : ℕ), 0 < s → 0 < M →
    ∀ (D : Matrix (Fin n) (Fin d) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
      (f : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m))
      (eps deltaSM deltaM : ℝ) (f_hat : EuclideanSpace ℝ (Fin n))
      (T0 : Finset (Fin d)) (T : ℕ → Finset (Fin d)),
      isTightFrame D →
      0 ≤ deltaSM → deltaSM ≤ 1 → 0 ≤ deltaM →
      hasDRIP A D (s + M) deltaSM →
      hasDRIP A D M deltaM →
      0 ≤ eps →
      ‖z‖ ≤ eps →
      isP1Minimizer A D (applyMat A f + z) eps f_hat →
      isTopK T0 (applyMat D.transpose f) s →
      let h := f - f_hat
      isTailPartition T0 T M (applyMat D.transpose h) →
      let T01 := T0 ∪ T 1
      let rho := (s : ℝ) / (M : ℝ)
      let eta := 2 * l1Norm (projCoords T0ᶜ (applyMat D.transpose f)) / Real.sqrt s
      Real.sqrt (1 - deltaSM) * ‖applyMat D (projCoords T01 (applyMat D.transpose h))‖ -
        Real.sqrt (rho * (1 + deltaM)) * (‖h‖ + eta) ≤ 2 * eps

/-- Lemma 2.5 (side): Bounding the squared error norm. -/
def claim_7 : Prop :=
  ∀ (n d m s M : ℕ), 0 < s → 0 < M →
    ∀ (D : Matrix (Fin n) (Fin d) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
      (f : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m))
      (eps : ℝ) (f_hat : EuclideanSpace ℝ (Fin n))
      (T0 : Finset (Fin d)) (T : ℕ → Finset (Fin d)),
      isTightFrame D →
      0 ≤ eps →
      ‖z‖ ≤ eps →
      isP1Minimizer A D (applyMat A f + z) eps f_hat →
      isTopK T0 (applyMat D.transpose f) s →
      let h := f - f_hat
      isTailPartition T0 T M (applyMat D.transpose h) →
      let T01 := T0 ∪ T 1
      let rho := (s : ℝ) / (M : ℝ)
      let eta := 2 * l1Norm (projCoords T0ᶜ (applyMat D.transpose f)) / Real.sqrt s
      ‖h‖ ^ 2 ≤
        ‖h‖ * ‖applyMat D (projCoords T01 (applyMat D.transpose h))‖ +
        rho * (‖projCoords T0 (applyMat D.transpose h)‖ + eta) ^ 2

/-- Lemma 2.6 (lem): Weighted AM-GM / Young inequality. -/
def claim_8 : Prop :=
  ∀ (u v c : ℝ), 0 < c → u * v ≤ c * u ^ 2 / 2 + v ^ 2 / (2 * c)

-- ============================================================================
-- Part 3: Helper Lemmas for Matrices, Tight Frames, Norms, and Partitions
-- ============================================================================

private lemma applyMat_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    applyMat M x i = ∑ j : Fin n, M i j * x j := by
  simp [applyMat, Matrix.mulVec, dotProduct]

private lemma applyMat_add {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    applyMat M (x + y) = applyMat M x + applyMat M y := by
  ext i
  simp [applyMat_apply, mul_add, Finset.sum_add_distrib]

private lemma applyMat_sub {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    applyMat M (x - y) = applyMat M x - applyMat M y := by
  ext i
  simp [applyMat_apply, mul_sub, Finset.sum_sub_distrib]

private lemma applyMat_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    applyMat M (-x) = -applyMat M x := by
  ext i
  simp [applyMat_apply]

private lemma applyMat_smul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    applyMat M (c • x) = c • applyMat M x := by
  ext i
  simp [applyMat_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma applyMat_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    applyMat M 0 = 0 := by
  ext i
  simp [applyMat_apply]

private lemma applyMat_sum {ι : Type*} {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset ι) (g : ι → EuclideanSpace ℝ (Fin n)) :
    applyMat M (∑ k ∈ S, g k) = ∑ k ∈ S, applyMat M (g k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [applyMat_zero]
  | insert a S ha ih => simp [Finset.sum_insert ha, applyMat_add, ih]

private lemma applyMat_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    applyMat (A * B) x = applyMat A (applyMat B x) := by
  ext i
  simp [applyMat, Matrix.mulVec_mulVec]

private lemma applyMat_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    applyMat (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  ext i
  simp [applyMat, Matrix.one_mulVec]

private lemma inner_applyMat_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (applyMat M x) y = inner ℝ x (applyMat M.transpose y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, applyMat_apply,
    Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private lemma norm_sq_eq_sum_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]

private lemma l1Norm_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma l1Norm_projCoords {d : ℕ} (T : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    l1Norm (projCoords T x) = ∑ i ∈ T, |x i| := by
  have h : ∀ i : Fin d, |projCoords T x i| = if i ∈ T then |x i| else 0 := by
    intro i; by_cases hi : i ∈ T <;> simp [projCoords, hi]
  simp only [l1Norm, h, Finset.sum_ite_mem, Finset.univ_inter]

private lemma l1Norm_split {d : ℕ} (T : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    l1Norm x = l1Norm (projCoords T x) + l1Norm (projCoords Tᶜ x) := by
  rw [l1Norm_projCoords, l1Norm_projCoords, l1Norm]
  exact (Finset.sum_add_sum_compl T (fun i => |x i|)).symm

private lemma norm_sq_projCoords {d : ℕ} (T : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖projCoords T x‖ ^ 2 = ∑ i ∈ T, (x i) ^ 2 := by
  rw [norm_sq_eq_sum_sq]
  have h : ∀ i : Fin d, (projCoords T x i) ^ 2 = if i ∈ T then (x i) ^ 2 else 0 := by
    intro i; by_cases hi : i ∈ T <;> simp [projCoords, hi]
  simp_rw [h, Finset.sum_ite_mem, Finset.univ_inter]

private lemma norm_sq_split {d : ℕ} (T : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ‖projCoords T x‖ ^ 2 + ‖projCoords Tᶜ x‖ ^ 2 := by
  rw [norm_sq_eq_sum_sq, norm_sq_projCoords, norm_sq_projCoords]
  exact (Finset.sum_add_sum_compl T (fun i => (x i) ^ 2)).symm

private lemma projCoords_add {d : ℕ} (T : Finset (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    projCoords T (x + y) = projCoords T x + projCoords T y := by
  ext i; by_cases hi : i ∈ T <;> simp [projCoords, hi]

private lemma projCoords_union_of_disjoint {d : ℕ} {S T : Finset (Fin d)}
    (hdisj : Disjoint S T) (x : EuclideanSpace ℝ (Fin d)) :
    projCoords (S ∪ T) x = projCoords S x + projCoords T x := by
  ext i
  by_cases hS : i ∈ S
  · have hT : i ∉ T := Finset.disjoint_left.mp hdisj hS
    simp [projCoords, hS, hT]
  · by_cases hT : i ∈ T <;> simp [projCoords, hS, hT]

private lemma norm_sq_projCoords_union {d : ℕ} {S T : Finset (Fin d)}
    (hdisj : Disjoint S T) (x : EuclideanSpace ℝ (Fin d)) :
    ‖projCoords (S ∪ T) x‖ ^ 2 = ‖projCoords S x‖ ^ 2 + ‖projCoords T x‖ ^ 2 := by
  simp_rw [norm_sq_projCoords, Finset.sum_union hdisj]

private lemma norm_projCoords_le {d : ℕ} (T : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖projCoords T x‖ ≤ ‖x‖ := by
  have h : ‖projCoords T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_split T x]; linarith [sq_nonneg ‖projCoords Tᶜ x‖]
  nlinarith [norm_nonneg (projCoords T x), norm_nonneg x]

private lemma projCoords_isSparse {d : ℕ} (T : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : isSparse (projCoords T x) T.card := by
  unfold isSparse
  refine Finset.card_le_card ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, projCoords] at hi
  by_contra hni
  simp [hni] at hi

private lemma tightFrame_reconstruct {n d : ℕ} {D : Matrix (Fin n) (Fin d) ℝ}
    (hD : isTightFrame D) (x : EuclideanSpace ℝ (Fin n)) :
    applyMat D (applyMat D.transpose x) = x := by
  rw [← applyMat_mul, hD, applyMat_one]

private lemma tightFrame_isometry {n d : ℕ} {D : Matrix (Fin n) (Fin d) ℝ}
    (hD : isTightFrame D) (x : EuclideanSpace ℝ (Fin n)) :
    ‖applyMat D.transpose x‖ = ‖x‖ := by
  have hsq : ‖applyMat D.transpose x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← inner_applyMat_left, tightFrame_reconstruct hD]
  nlinarith [norm_nonneg (applyMat D.transpose x), norm_nonneg x]

private lemma tightFrame_norm_applyMat_le {n d : ℕ} {D : Matrix (Fin n) (Fin d) ℝ}
    (hD : isTightFrame D) (y : EuclideanSpace ℝ (Fin d)) :
    ‖applyMat D y‖ ≤ ‖y‖ := by
  have h1 : ‖applyMat D y‖ ^ 2 = inner ℝ (applyMat D.transpose (applyMat D y)) y := by
    rw [← real_inner_self_eq_norm_sq, inner_applyMat_left, real_inner_comm]
  have h2 : inner ℝ (applyMat D.transpose (applyMat D y)) y ≤
      ‖applyMat D.transpose (applyMat D y)‖ * ‖y‖ := real_inner_le_norm _ _
  rw [tightFrame_isometry hD] at h2
  nlinarith [norm_nonneg (applyMat D y), norm_nonneg y]

private lemma inner_projCoords_tightFrame {n d : ℕ} (D : Matrix (Fin n) (Fin d) ℝ)
    (T : Finset (Fin d)) (h : EuclideanSpace ℝ (Fin n)) :
    inner ℝ h (applyMat D (projCoords T (applyMat D.transpose h))) =
      ‖projCoords T (applyMat D.transpose h)‖ ^ 2 := by
  rw [real_inner_comm, inner_applyMat_left, ← real_inner_self_eq_norm_sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T <;> simp [projCoords, hi]

private lemma l1Norm_projCoords_le_sqrt_mul_norm {d : ℕ} (T : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    l1Norm (projCoords T x) ≤ Real.sqrt T.card * ‖projCoords T x‖ := by
  rw [l1Norm_projCoords]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun i => |x i|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hns : ∑ i ∈ T, (x i) ^ 2 = ‖projCoords T x‖ ^ 2 := (norm_sq_projCoords T x).symm
  rw [hns] at hcs
  have hrhs : (Real.sqrt T.card * ‖projCoords T x‖) ^ 2 = T.card * ‖projCoords T x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hnn1 : 0 ≤ ∑ i ∈ T, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnn2 : 0 ≤ Real.sqrt T.card * ‖projCoords T x‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith

private lemma tail_block_empty_of_gt {d M : ℕ} {T0 : Finset (Fin d)}
    {T : ℕ → Finset (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hpart : isTailPartition T0 T M x) :
    ∀ j : ℕ, d < j → T j = ∅ := by
  rcases hpart with ⟨_, hdisj, _, _, hfull, _⟩
  intro j hj
  by_contra hne
  have hne' : (T j).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  have hcard_ge : ∀ k : ℕ, 1 ≤ k → k ≤ j → 1 ≤ (T k).card := by
    intro k hk hkj
    induction hdiff : j - k generalizing k with
    | zero =>
      have : k = j := by omega
      rw [this]; exact hne'.card_pos
    | succ r ih =>
      have hsucc : (T (k + 1)).Nonempty :=
        Finset.card_pos.mp (ih (k + 1) (by omega) (by omega) (by omega))
      rw [hfull k hk hsucc]
      exact hM
  have hsub : (Finset.Icc 1 j).biUnion T ⊆ Finset.univ := Finset.subset_univ _
  have hsum_le : ∑ k ∈ Finset.Icc 1 j, (T k).card ≤ d := by
    calc ∑ k ∈ Finset.Icc 1 j, (T k).card
        = ((Finset.Icc 1 j).biUnion T).card := by
          symm
          refine Finset.card_biUnion fun a ha b hb hab => ?_
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
          exact hdisj a b ha.1 hb.1 hab
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card hsub
      _ = d := by simp
  have hsum_ge : j ≤ ∑ k ∈ Finset.Icc 1 j, (T k).card := by
    calc j = (Finset.Icc 1 j).card := by simp
      _ = ∑ _k ∈ Finset.Icc 1 j, 1 := by simp
      _ ≤ ∑ k ∈ Finset.Icc 1 j, (T k).card := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_Icc] at hk
          exact hcard_ge k hk.1 hk.2
  omega

private lemma tail_sum_eq_Icc {d M : ℕ} {T0 : Finset (Fin d)}
    {T : ℕ → Finset (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hpart : isTailPartition T0 T M x) :
    (∑' j : ℕ, if 2 ≤ j then ‖projCoords (T j) x‖ else 0) =
      ∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) x‖ := by
  have hempty := tail_block_empty_of_gt hM hpart
  have hsupp : Function.support (fun j : ℕ => if 2 ≤ j then ‖projCoords (T j) x‖ else 0) ⊆
      (Finset.Icc 2 d : Set ℕ) := by
    intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    simp only [Finset.mem_coe, Finset.mem_Icc]
    by_cases h2 : 2 ≤ j
    · refine ⟨h2, ?_⟩
      by_contra hgt
      push Not at hgt
      have hTj : T j = ∅ := hempty j hgt
      have : projCoords (T j) x = 0 := by ext i; simp [projCoords, hTj]
      simp [h2, this] at hj
    · simp [h2] at hj
  rw [tsum_eq_sum (s := Finset.Icc 2 d)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    simp [hj.1]
  · intro j hj
    by_contra hne
    exact hj (hsupp hne)

private lemma tail_biUnion_eq_compl {d M : ℕ} {T0 : Finset (Fin d)}
    {T : ℕ → Finset (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hpart : isTailPartition T0 T M x) :
    (Finset.Icc 1 d).biUnion T = T0ᶜ := by
  have hempty := tail_block_empty_of_gt hM hpart
  rcases hpart with ⟨hdisj0, _, hcov, _, _, _⟩
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_compl]
  constructor
  · rintro ⟨j, hj, hk⟩
    exact Finset.disjoint_right.mp (hdisj0 j hj.1) hk
  · intro hk
    rcases hcov k hk with ⟨j, hj1, hkj⟩
    have hjd : j ≤ d := by
      by_contra hgt
      push Not at hgt
      rw [hempty j hgt] at hkj
      exact (Finset.notMem_empty k hkj).elim
    exact ⟨j, ⟨hj1, hjd⟩, hkj⟩

private lemma tail_block_l2_le_prev_l1 {d M : ℕ} {T0 : Finset (Fin d)}
    {T : ℕ → Finset (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hM : 0 < M) (hpart : isTailPartition T0 T M x) (j : ℕ) (hj : 1 ≤ j) :
    ‖projCoords (T (j + 1)) x‖ ≤ l1Norm (projCoords (T j) x) / Real.sqrt M := by
  rcases hpart with ⟨_, _, _, hcard, hfull, hdec⟩
  by_cases hne : (T (j + 1)).Nonempty
  · have hTj : (T j).card = M := hfull j hj hne
    have hpt : ∀ b ∈ T (j + 1), |x b| ≤ l1Norm (projCoords (T j) x) / (M : ℝ) := by
      intro b hb
      rw [l1Norm_projCoords]
      have hsum : (M : ℝ) * |x b| ≤ ∑ a ∈ T j, |x a| := by
        calc (M : ℝ) * |x b|
            = ∑ _a ∈ T j, |x b| := by simp [hTj]
          _ ≤ ∑ a ∈ T j, |x a| := Finset.sum_le_sum fun a ha => hdec j hj a ha b hb
      have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      rw [le_div_iff₀ hMp, mul_comm]
      exact hsum
    have hsq : ‖projCoords (T (j + 1)) x‖ ^ 2 ≤
        (l1Norm (projCoords (T j) x) / Real.sqrt M) ^ 2 := by
      rw [norm_sq_projCoords, div_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
      have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      calc ∑ b ∈ T (j + 1), (x b) ^ 2
          = ∑ b ∈ T (j + 1), |x b| ^ 2 := by simp_rw [sq_abs]
        _ ≤ ∑ _b ∈ T (j + 1), (l1Norm (projCoords (T j) x) / (M : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun b hb => ?_
            have := hpt b hb
            nlinarith [abs_nonneg (x b)]
        _ = ((T (j + 1)).card : ℝ) * (l1Norm (projCoords (T j) x) / (M : ℝ)) ^ 2 := by simp
        _ ≤ (M : ℝ) * (l1Norm (projCoords (T j) x) / (M : ℝ)) ^ 2 := by
            gcongr; exact_mod_cast hcard (j + 1) (by omega)
        _ = l1Norm (projCoords (T j) x) ^ 2 / (M : ℝ) := by field_simp
    have hrhs_nn : 0 ≤ l1Norm (projCoords (T j) x) / Real.sqrt M :=
      div_nonneg (l1Norm_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [norm_nonneg (projCoords (T (j + 1)) x)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : projCoords (T (j + 1)) x = 0 := by ext i; simp [projCoords, hne]
    rw [hzero, norm_zero]
    exact div_nonneg (l1Norm_nonneg _) (Real.sqrt_nonneg _)

private lemma exists_tailPartition {d M : ℕ} (hM : 0 < M) (T0 : Finset (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ T : ℕ → Finset (Fin d), isTailPartition T0 T M x := by
  classical
  let cmp : Fin d → Fin d → Bool := fun a b => decide (|x b| ≤ |x a|)
  let L : List (Fin d) := (T0ᶜ.toList).mergeSort cmp
  have hperm : L.Perm T0ᶜ.toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr T0ᶜ.nodup_toList
  have hsorted : L.Pairwise (fun a b => |x b| ≤ |x a|) := by
    have hp := List.pairwise_mergeSort (l := T0ᶜ.toList) (le := cmp)
      (by intro a b c hab hbc; simp only [cmp, decide_eq_true_eq] at *; linarith)
      (by intro a b; simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact le_total (|x b|) (|x a|))
    exact hp.imp fun h => of_decide_eq_true h
  let chunk : ℕ → Finset (Fin d) := fun j =>
    if j = 0 then ∅ else ((L.drop ((j - 1) * M)).take M).toFinset
  refine ⟨chunk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hj0 : j ≠ 0 := by omega
    refine Finset.disjoint_left.mpr fun k hk0 hkj => ?_
    simp only [chunk, hj0, ite_false, List.mem_toFinset] at hkj
    have hmemL : k ∈ L := List.mem_of_mem_drop (List.mem_of_mem_take hkj)
    have hmemC : k ∈ T0ᶜ := Finset.mem_toList.mp (hperm.mem_iff.mp hmemL)
    exact (Finset.mem_compl.mp hmemC) hk0
  · intro i j hi hj hij
    have hi0 : i ≠ 0 := by omega
    have hj0 : j ≠ 0 := by omega
    refine Finset.disjoint_left.mpr fun k hki hkj => ?_
    simp only [chunk, hi0, hj0, ite_false, List.mem_toFinset] at hki hkj
    rw [List.mem_iff_getElem] at hki hkj
    rcases hki with ⟨pi, hpi, hki⟩
    rcases hkj with ⟨pj, hpj, hkj⟩
    rw [List.length_take, List.length_drop] at hpi hpj
    simp only [List.getElem_take, List.getElem_drop] at hki hkj
    have hpiM : pi < M := lt_of_lt_of_le hpi (Nat.min_le_left _ _)
    have hpjM : pj < M := lt_of_lt_of_le hpj (Nat.min_le_left _ _)
    have hi_idx : (i - 1) * M + pi < L.length := by
      have := lt_of_lt_of_le hpi (Nat.min_le_right _ _); omega
    have hj_idx : (j - 1) * M + pj < L.length := by
      have := lt_of_lt_of_le hpj (Nat.min_le_right _ _); omega
    have heq_idx : (i - 1) * M + pi = (j - 1) * M + pj :=
      hnodup.getElem_inj_iff.mp (hki.trans hkj.symm)
    have hdiv : ((i - 1) * M + pi) / M = ((j - 1) * M + pj) / M := congrArg (· / M) heq_idx
    rw [mul_comm (i - 1) M, mul_comm (j - 1) M,
        Nat.mul_add_div hM, Nat.div_eq_of_lt hpiM, add_zero,
        Nat.mul_add_div hM, Nat.div_eq_of_lt hpjM, add_zero] at hdiv
    omega
  · intro k hk
    have hmemL : k ∈ L := hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_compl.mpr hk))
    rcases List.mem_iff_getElem.mp hmemL with ⟨idx, hidx, rfl⟩
    refine ⟨idx / M + 1, Nat.succ_pos _, ?_⟩
    simp only [chunk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel, List.mem_toFinset, List.mem_iff_getElem]
    refine ⟨idx % M, ?_, ?_⟩
    · rw [List.length_take, List.length_drop]
      refine lt_min (Nat.mod_lt idx hM) ?_
      have hdm : idx / M * M + idx % M = idx := by rw [mul_comm]; exact Nat.div_add_mod idx M
      omega
    · simp only [List.getElem_take, List.getElem_drop]
      congr 1
      have hdm : idx / M * M + idx % M = idx := by rw [mul_comm]; exact Nat.div_add_mod idx M
      exact hdm
  · intro j hj
    have hj0 : j ≠ 0 := by omega
    simp only [chunk, hj0, ite_false]
    calc ((L.drop ((j - 1) * M)).take M).toFinset.card
        ≤ ((L.drop ((j - 1) * M)).take M).length := List.toFinset_card_le _
      _ ≤ M := List.length_take_le _ _
  · intro j hj hne
    have hj0 : j ≠ 0 := by omega
    have hj1 : j + 1 ≠ 0 := by omega
    simp only [chunk, hj0, hj1, ite_false] at hne ⊢
    rcases hne with ⟨b, hb⟩
    simp only [List.mem_toFinset, List.mem_iff_getElem] at hb
    rcases hb with ⟨pb, hpb, _⟩
    rw [List.length_take, List.length_drop] at hpb
    have hpb_lt : pb < L.length - (j + 1 - 1) * M := lt_of_lt_of_le hpb (Nat.min_le_right _ _)
    rw [Nat.add_sub_cancel] at hpb_lt
    have hlen : j * M < L.length := by omega
    have hstep : j * M = (j - 1) * M + M := by
      cases j with
      | zero => omega
      | succ k => simp [Nat.add_mul]
    have hsub_len : M ≤ (L.drop ((j - 1) * M)).length := by
      rw [List.length_drop]; omega
    have hnd : ((L.drop ((j - 1) * M)).take M).Nodup :=
      List.Pairwise.take (List.Pairwise.drop hnodup)
    rw [List.toFinset_card_of_nodup hnd, List.length_take, Nat.min_eq_left hsub_len]
  · intro j hj a ha b hb
    have hj0 : j ≠ 0 := by omega
    have hj1 : j + 1 ≠ 0 := by omega
    simp only [chunk, hj0, hj1, ite_false, List.mem_toFinset, List.mem_iff_getElem] at ha hb
    rcases ha with ⟨pa, hpa, rfl⟩
    rcases hb with ⟨pb, hpb, rfl⟩
    rw [List.length_take, List.length_drop] at hpa hpb
    simp only [List.getElem_take, List.getElem_drop]
    have hpaM : pa < M := lt_of_lt_of_le hpa (Nat.min_le_left _ _)
    have hia : (j - 1) * M + pa < L.length := by
      have := lt_of_lt_of_le hpa (Nat.min_le_right _ _); omega
    have hpb_lt : pb < L.length - (j + 1 - 1) * M := lt_of_lt_of_le hpb (Nat.min_le_right _ _)
    rw [Nat.add_sub_cancel] at hpb_lt
    have hib : j * M + pb < L.length := by omega
    have hstep : j * M = (j - 1) * M + M := by
      cases j with
      | zero => omega
      | succ k => simp [Nat.add_mul]
    have hlt : (j - 1) * M + pa < j * M + pb := by omega
    exact List.pairwise_iff_getElem.mp hsorted _ _ hia hib hlt

private lemma exists_bestSparseApprox_topK {d s : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (fs : EuclideanSpace ℝ (Fin d)) (hfs : isBestSparseApprox x s fs) :
    ∃ T0 : Finset (Fin d), isTopK T0 x s ∧ x - fs = projCoords T0ᶜ x := by
  classical
  rcases hfs with ⟨hsp, hmin⟩
  let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => fs i ≠ 0)
  have hScard : S.card ≤ s := hsp
  have hS_eq : ∀ i ∈ S, fs i = x i := by
    intro i hi
    by_contra hne
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k => if k = i then x i else fs k)
    have hysp : isSparse y s := by
      refine le_trans (Finset.card_le_card ?_) hScard
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y] at hk
      by_cases hki : k = i
      · subst hki; exact hi
      · simp only [hki, ite_false] at hk
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hk
    have hlt : ‖x - y‖ ^ 2 < ‖x - fs‖ ^ 2 := by
      rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq]
      refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ i, ?_⟩
      · intro k _
        by_cases hki : k = i
        · subst hki; simp [y, sq_nonneg]
        · simp [y, hki]
      · simp only [PiLp.sub_apply, y, ite_true, sub_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
        have hsub : x i - fs i ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        positivity
    have := hmin y hysp
    nlinarith [norm_nonneg (x - y), norm_nonneg (x - fs)]
  have htop_S : ∀ i ∈ S, ∀ j ∉ S, |x j| ≤ |x i| := by
    intro i hi j hj
    by_contra hgt
    push Not at hgt
    let y : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun k => if k = j then x j else if k = i then 0 else fs k)
    have hysp : isSparse y s := by
      have hsub : Finset.univ.filter (fun k : Fin d => y k ≠ 0) ⊆ insert j (S.erase i) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, y] at hk
        by_cases hkj : k = j
        · subst hkj; exact Finset.mem_insert_self _ _
        · simp only [hkj, ite_false] at hk
          by_cases hki : k = i
          · simp [hki] at hk
          · simp only [hki, ite_false] at hk
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hki, by
              simp [S, hk]⟩)
      have hj_ne : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
      calc (Finset.univ.filter (fun k : Fin d => y k ≠ 0)).card
          ≤ (insert j (S.erase i)).card := Finset.card_le_card hsub
        _ = (S.erase i).card + 1 := Finset.card_insert_of_notMem hj_ne
        _ = S.card := Finset.card_erase_add_one hi
        _ ≤ s := hScard
    have hlt : ‖x - y‖ ^ 2 < ‖x - fs‖ ^ 2 := by
      rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq]
      have hsum_diff : (∑ k : Fin d, (x k - fs k) ^ 2) - ∑ k : Fin d, (x k - y k) ^ 2 =
          (x j) ^ 2 - (x i) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ k : Fin d, (x k - fs k) ^ 2 - (x k - y k) ^ 2 =
            (if k = j then (x j) ^ 2 else 0) + (if k = i then -(x i) ^ 2 else 0) := by
          intro k
          have hji : j ≠ i := fun h => hj (h ▸ hi)
          by_cases hkj : k = j
          · subst hkj
            have hfsj : fs k = 0 := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
              exact hj
            simp [y, hji, hfsj]
          · by_cases hki : k = i
            · subst hki
              have hfsi : fs k = x k := hS_eq k hi
              simp [y, hkj, hfsi]
            · simp [y, hkj, hki]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      have hsq_lt : (x i) ^ 2 < (x j) ^ 2 := by
        have := sq_abs (x i); have := sq_abs (x j)
        nlinarith [abs_nonneg (x i), abs_nonneg (x j)]
      simp only [PiLp.sub_apply] at hsum_diff ⊢
      linarith
    have := hmin y hysp
    nlinarith [norm_nonneg (x - y), norm_nonneg (x - fs)]
  have hfs_eq_proj : fs = projCoords S x := by
    ext i
    by_cases hi : i ∈ S
    · simp [projCoords, hi, hS_eq i hi]
    · have hfsi : fs i = 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact hi
      have hi' : i ∉ S := hi
      simp [projCoords, hi', hfsi]
  by_cases hfull : S.card = min s d
  · refine ⟨S, ⟨hfull, htop_S⟩, ?_⟩
    ext i
    rw [hfs_eq_proj]
    by_cases hi : i ∈ S <;> simp [projCoords, hi]
  · have hlt_min : S.card < min s d := by
      have : S.card ≤ d := by
        calc S.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = d := by simp
      omega
    have hzero_compl : ∀ j ∉ S, x j = 0 := by
      intro j hj
      by_contra hxj
      let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k => if k = j then x j else fs k)
      have hysp : isSparse y s := by
        have hsub : Finset.univ.filter (fun k : Fin d => y k ≠ 0) ⊆ insert j S := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, y] at hk
          by_cases hkj : k = j
          · subst hkj; exact Finset.mem_insert_self _ _
          · simp only [hkj, ite_false] at hk
            exact Finset.mem_insert_of_mem (by simp [S, hk])
        calc (Finset.univ.filter (fun k : Fin d => y k ≠ 0)).card
            ≤ (insert j S).card := Finset.card_le_card hsub
          _ = S.card + 1 := Finset.card_insert_of_notMem hj
          _ ≤ s := by omega
      have hlt : ‖x - y‖ ^ 2 < ‖x - fs‖ ^ 2 := by
        rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq]
        refine Finset.sum_lt_sum ?_ ⟨j, Finset.mem_univ j, ?_⟩
        · intro k _
          by_cases hkj : k = j
          · subst hkj; simp [y, sq_nonneg]
          · simp [y, hkj]
        · have hfsj : fs j = 0 := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
            exact hj
          simp only [PiLp.sub_apply, y, ite_true, sub_self, hfsj, sub_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          positivity
      have := hmin y hysp
      nlinarith [norm_nonneg (x - y), norm_nonneg (x - fs)]
    have hrem : min s d - S.card ≤ Sᶜ.card := by
      have := Finset.card_compl S
      simp only [Fintype.card_fin] at this
      omega
    rcases Finset.exists_subset_card_eq hrem with ⟨R, hRsub, hRcard⟩
    let T0 : Finset (Fin d) := S ∪ R
    have hdisj : Disjoint S R := Finset.disjoint_left.mpr fun k hkS hkR =>
      (Finset.mem_compl.mp (hRsub hkR)) hkS
    refine ⟨T0, ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hRcard]; omega
    · intro i _ j hj
      have hjS : j ∉ S := fun h => hj (Finset.mem_union_left R h)
      simp [hzero_compl j hjS]
    · ext i
      rw [hfs_eq_proj]
      by_cases hi : i ∈ S
      · have hiT : i ∈ T0 := Finset.mem_union_left R hi
        simp [projCoords, hi, hiT]
      · have hxi : x i = 0 := hzero_compl i hi
        by_cases hiT : i ∈ T0 <;> simp [projCoords, hi, hiT, hxi]

-- ============================================================================
-- Part 4: Proofs of Lemmas 2.6, 2.1, 2.2, 2.3, 2.4, 2.5
-- ============================================================================

theorem prove_claim_8 : claim_8 := by
  intro u v c hc
  have hsq : 0 ≤ (c * u - v) ^ 2 := sq_nonneg _
  have hdiff : c * u ^ 2 / 2 + v ^ 2 / (2 * c) - u * v = (c * u - v) ^ 2 / (2 * c) := by
    field_simp; ring
  have hnn : 0 ≤ (c * u - v) ^ 2 / (2 * c) := div_nonneg hsq (by linarith)
  linarith

theorem prove_claim_3 : claim_3 := by
  intro n d m s _ D A f z eps f_hat T0 _ _ hz hp1 _ h
  have hf_feas : ‖applyMat A f - (applyMat A f + z)‖ ≤ eps := by
    simpa [norm_neg] using hz
  have hmin : l1Norm (applyMat D.transpose f_hat) ≤ l1Norm (applyMat D.transpose f) :=
    hp1.2 f hf_feas
  have hf_hat_eq : applyMat D.transpose f_hat =
      applyMat D.transpose f - applyMat D.transpose h := by
    simp only [h, applyMat_sub]; abel
  rw [hf_hat_eq] at hmin
  have hsplit_f := l1Norm_split T0 (applyMat D.transpose f)
  have hsplit_sub := l1Norm_split T0 (applyMat D.transpose f - applyMat D.transpose h)
  have hT0_lb : l1Norm (projCoords T0 (applyMat D.transpose f)) -
      l1Norm (projCoords T0 (applyMat D.transpose h)) ≤
      l1Norm (projCoords T0 (applyMat D.transpose f - applyMat D.transpose h)) := by
    simp only [l1Norm_projCoords, PiLp.sub_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    linarith [abs_sub_abs_le_abs_sub (applyMat D.transpose f i) (applyMat D.transpose h i)]
  have hT0c_lb : l1Norm (projCoords T0ᶜ (applyMat D.transpose h)) -
      l1Norm (projCoords T0ᶜ (applyMat D.transpose f)) ≤
      l1Norm (projCoords T0ᶜ (applyMat D.transpose f - applyMat D.transpose h)) := by
    simp only [l1Norm_projCoords, PiLp.sub_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := abs_sub_abs_le_abs_sub (applyMat D.transpose h i) (applyMat D.transpose f i)
    rw [abs_sub_comm] at this
    linarith
  linarith

theorem prove_claim_4 : claim_4 := by
  intro n d m s M hs hM D A f z eps f_hat T0 T hD _ hz hp1 htop h hpart rho eta
  rw [tail_sum_eq_Icc hM hpart]
  have hcone : l1Norm (projCoords T0ᶜ (applyMat D.transpose h)) ≤
      2 * l1Norm (projCoords T0ᶜ (applyMat D.transpose f)) +
      l1Norm (projCoords T0 (applyMat D.transpose h)) :=
    prove_claim_3 n d m s hs D A f z eps f_hat T0 hD (by linarith [norm_nonneg z]) hz hp1 htop
  have hstep1 : ∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) (applyMat D.transpose h)‖ ≤
      ∑ j ∈ Finset.Icc 1 d, l1Norm (projCoords (T j) (applyMat D.transpose h)) / Real.sqrt M := by
    have hshift : ∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) (applyMat D.transpose h)‖ =
        ∑ j ∈ Finset.Icc 1 (d - 1), ‖projCoords (T (j + 1)) (applyMat D.transpose h)‖ := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro b hb; simp only [Finset.mem_Icc] at hb ⊢
        exact ⟨b + 1, by omega, by omega⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        rw [Nat.sub_add_cancel (by omega)]
    rw [hshift]
    calc ∑ j ∈ Finset.Icc 1 (d - 1), ‖projCoords (T (j + 1)) (applyMat D.transpose h)‖
        ≤ ∑ j ∈ Finset.Icc 1 (d - 1),
            l1Norm (projCoords (T j) (applyMat D.transpose h)) / Real.sqrt M := by
          refine Finset.sum_le_sum fun j hj => ?_
          simp only [Finset.mem_Icc] at hj
          exact tail_block_l2_le_prev_l1 hM hpart j hj.1
      _ ≤ ∑ j ∈ Finset.Icc 1 d,
            l1Norm (projCoords (T j) (applyMat D.transpose h)) / Real.sqrt M := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro j _ _; exact div_nonneg (l1Norm_nonneg _) (Real.sqrt_nonneg _)
  have hsum_l1 : ∑ j ∈ Finset.Icc 1 d, l1Norm (projCoords (T j) (applyMat D.transpose h)) =
      l1Norm (projCoords T0ᶜ (applyMat D.transpose h)) := by
    simp_rw [l1Norm_projCoords]
    rw [← Finset.sum_biUnion, tail_biUnion_eq_compl hM hpart]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    exact hpart.2.1 a b ha.1 hb.1 hab
  have hcs : l1Norm (projCoords T0 (applyMat D.transpose h)) ≤
      Real.sqrt s * ‖projCoords T0 (applyMat D.transpose h)‖ := by
    calc l1Norm (projCoords T0 (applyMat D.transpose h))
        ≤ Real.sqrt T0.card * ‖projCoords T0 (applyMat D.transpose h)‖ :=
          l1Norm_projCoords_le_sqrt_mul_norm _ _
      _ ≤ Real.sqrt s * ‖projCoords T0 (applyMat D.transpose h)‖ := by
          gcongr
          rw [htop.1]
          exact_mod_cast Nat.min_le_left s d
  have hsq_s : 0 < Real.sqrt s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)
  have hsq_M : 0 < Real.sqrt M := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
  calc ∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) (applyMat D.transpose h)‖
      ≤ l1Norm (projCoords T0ᶜ (applyMat D.transpose h)) / Real.sqrt M := by
        rw [← hsum_l1, Finset.sum_div]; exact hstep1
    _ ≤ (2 * l1Norm (projCoords T0ᶜ (applyMat D.transpose f)) +
          Real.sqrt s * ‖projCoords T0 (applyMat D.transpose h)‖) / Real.sqrt M := by
        gcongr; linarith
    _ = Real.sqrt rho * (‖projCoords T0 (applyMat D.transpose h)‖ + eta) := by
        simp only [rho, eta, Real.sqrt_div (Nat.cast_nonneg s)]
        field_simp
        ring

theorem prove_claim_5 : claim_5 := by
  intro n d m D A f z eps f_hat _ hz hp1
  have h1 : applyMat A (f - f_hat) = -(applyMat A f_hat - (applyMat A f + z)) - z := by
    rw [applyMat_sub]; abel
  rw [h1]
  calc ‖-(applyMat A f_hat - (applyMat A f + z)) - z‖
      ≤ ‖-(applyMat A f_hat - (applyMat A f + z))‖ + ‖z‖ := norm_sub_le _ _
    _ = ‖applyMat A f_hat - (applyMat A f + z)‖ + ‖z‖ := by rw [norm_neg]
    _ ≤ eps + eps := add_le_add hp1.1 hz
    _ = 2 * eps := by ring

private lemma tightFrame_tail_decomp {n d M : ℕ} {D : Matrix (Fin n) (Fin d) ℝ}
    {T0 : Finset (Fin d)} {T : ℕ → Finset (Fin d)} {h : EuclideanSpace ℝ (Fin n)}
    (hD : isTightFrame D) (hM : 0 < M)
    (hpart : isTailPartition T0 T M (applyMat D.transpose h)) :
    h = applyMat D (projCoords (T0 ∪ T 1) (applyMat D.transpose h)) +
      ∑ j ∈ Finset.Icc 2 d, applyMat D (projCoords (T j) (applyMat D.transpose h)) := by
  have hdisj01 : Disjoint T0 (T 1) := hpart.1 1 le_rfl
  have hU_eq : (T0 ∪ T 1) ∪ (Finset.Icc 2 d).biUnion T = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ, iff_true]
    by_cases hk0 : k ∈ T0
    · left; left; exact hk0
    · have hkC : k ∈ (Finset.Icc 1 d).biUnion T := by
        rw [tail_biUnion_eq_compl hM hpart]; exact Finset.mem_compl.mpr hk0
      simp only [Finset.mem_biUnion, Finset.mem_Icc] at hkC
      rcases hkC with ⟨j, ⟨hj1, hjd⟩, hkj⟩
      by_cases hjeq : j = 1
      · left; right; exact hjeq ▸ hkj
      · right; exact ⟨j, ⟨by omega, hjd⟩, hkj⟩
  have hdisj_top : Disjoint (T0 ∪ T 1) ((Finset.Icc 2 d).biUnion T) := by
    refine Finset.disjoint_left.mpr fun k hk01 hktail => ?_
    simp only [Finset.mem_biUnion, Finset.mem_Icc] at hktail
    rcases hktail with ⟨j, ⟨hj2, _⟩, hkj⟩
    simp only [Finset.mem_union] at hk01
    rcases hk01 with hk0 | hk1
    · exact Finset.disjoint_left.mp (hpart.1 j (by omega)) hk0 hkj
    · exact Finset.disjoint_left.mp (hpart.2.1 1 j le_rfl (by omega) (by omega)) hk1 hkj
  have hsum_proj : ∀ (S : Finset ℕ) (x : EuclideanSpace ℝ (Fin d)),
      (∀ a ∈ S, 1 ≤ a) →
      projCoords (S.biUnion T) x = ∑ j ∈ S, projCoords (T j) x := by
    intro S x hS
    classical
    induction S using Finset.induction_on with
    | empty => ext i; simp [projCoords]
    | insert a S ha ih =>
      have ha1 : 1 ≤ a := hS a (Finset.mem_insert_self a S)
      have hS1 : ∀ b ∈ S, 1 ≤ b := fun b hb => hS b (Finset.mem_insert_of_mem hb)
      have hda : Disjoint (T a) (S.biUnion T) := by
        refine Finset.disjoint_left.mpr fun k hka hkS => ?_
        simp only [Finset.mem_biUnion] at hkS
        rcases hkS with ⟨b, hb, hkb⟩
        have hab : a ≠ b := fun h => ha (h ▸ hb)
        exact Finset.disjoint_left.mp (hpart.2.1 a b ha1 (hS1 b hb) hab) hka hkb
      rw [Finset.biUnion_insert, projCoords_union_of_disjoint hda, ih hS1, Finset.sum_insert ha]
  have hvec : applyMat D.transpose h =
      projCoords (T0 ∪ T 1) (applyMat D.transpose h) +
      ∑ j ∈ Finset.Icc 2 d, projCoords (T j) (applyMat D.transpose h) := by
    rw [← hsum_proj (Finset.Icc 2 d) _ (fun a ha => by simp only [Finset.mem_Icc] at ha; omega),
      ← projCoords_union_of_disjoint hdisj_top, hU_eq]
    ext i; simp [projCoords]
  calc h = applyMat D (applyMat D.transpose h) := (tightFrame_reconstruct hD h).symm
    _ = applyMat D (projCoords (T0 ∪ T 1) (applyMat D.transpose h) +
          ∑ j ∈ Finset.Icc 2 d, projCoords (T j) (applyMat D.transpose h)) := by
        conv_lhs => arg 2; rw [hvec]
    _ = applyMat D (projCoords (T0 ∪ T 1) (applyMat D.transpose h)) +
          ∑ j ∈ Finset.Icc 2 d, applyMat D (projCoords (T j) (applyMat D.transpose h)) := by
        rw [applyMat_add, applyMat_sum]

theorem prove_claim_6 : claim_6 := by
  intro n d m s M hs hM D A f z eps deltaSM deltaM f_hat T0 T
    hD _ hdeltaSM1 _ hdSM hdM heps hz hp1 htop h hpart T01 rho eta
  have htube : ‖applyMat A h‖ ≤ 2 * eps := prove_claim_5 n d m D A f z eps f_hat heps hz hp1
  have htail : ∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) (applyMat D.transpose h)‖ ≤
      Real.sqrt rho * (‖projCoords T0 (applyMat D.transpose h)‖ + eta) := by
    rw [← tail_sum_eq_Icc hM hpart]
    exact prove_claim_4 n d m s M hs hM D A f z eps f_hat T0 T hD heps hz hp1 htop hpart
  have hdecomp := tightFrame_tail_decomp hD hM hpart
  let u := applyMat D (projCoords T01 (applyMat D.transpose h))
  let w : ℕ → EuclideanSpace ℝ (Fin n) := fun j =>
    applyMat D (projCoords (T j) (applyMat D.transpose h))
  have hu_mem : inSigma D (s + M) u := by
    refine ⟨projCoords T01 (applyMat D.transpose h), ?_, rfl⟩
    refine le_trans (projCoords_isSparse _ _) ?_
    calc (T0 ∪ T 1).card ≤ T0.card + (T 1).card := Finset.card_union_le _ _
      _ ≤ s + M := Nat.add_le_add (by rw [htop.1]; exact Nat.min_le_left s d) (hpart.2.2.2.1 1 le_rfl)
  have hu_lb : Real.sqrt (1 - deltaSM) * ‖u‖ ≤ ‖applyMat A u‖ := by
    have hsq := (hdSM u hu_mem).1
    have h1 : (Real.sqrt (1 - deltaSM) * ‖u‖) ^ 2 = (1 - deltaSM) * ‖u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hnn : 0 ≤ Real.sqrt (1 - deltaSM) * ‖u‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (applyMat A u)]
  have hw_ub : ∀ j ∈ Finset.Icc 2 d,
      ‖applyMat A (w j)‖ ≤ Real.sqrt (1 + deltaM) * ‖projCoords (T j) (applyMat D.transpose h)‖ := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hwm : inSigma D M (w j) := by
      refine ⟨projCoords (T j) (applyMat D.transpose h), ?_, rfl⟩
      exact le_trans (projCoords_isSparse _ _) (hpart.2.2.2.1 j (by omega))
    have hsq := (hdM (w j) hwm).2
    have h1 : (Real.sqrt (1 + deltaM) * ‖w j‖) ^ 2 = (1 + deltaM) * ‖w j‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hnn : 0 ≤ Real.sqrt (1 + deltaM) * ‖w j‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hle1 : ‖applyMat A (w j)‖ ≤ Real.sqrt (1 + deltaM) * ‖w j‖ := by
      nlinarith [norm_nonneg (applyMat A (w j))]
    have hle2 : ‖w j‖ ≤ ‖projCoords (T j) (applyMat D.transpose h)‖ :=
      tightFrame_norm_applyMat_le hD _
    exact le_trans hle1 (mul_le_mul_of_nonneg_left hle2 (Real.sqrt_nonneg _))
  have htri : ‖applyMat A u‖ - ∑ j ∈ Finset.Icc 2 d, ‖applyMat A (w j)‖ ≤ ‖applyMat A h‖ := by
    have hAeq : applyMat A h = applyMat A u + ∑ j ∈ Finset.Icc 2 d, applyMat A (w j) := by
      rw [hdecomp, applyMat_add, applyMat_sum]
    have hsub : ‖applyMat A u‖ - ‖∑ j ∈ Finset.Icc 2 d, applyMat A (w j)‖ ≤ ‖applyMat A h‖ := by
      have := norm_sub_norm_le (applyMat A u) (-(∑ j ∈ Finset.Icc 2 d, applyMat A (w j)))
      simp only [sub_neg_eq_add, norm_neg] at this
      rw [← hAeq] at this
      exact this
    linarith [norm_sum_le (Finset.Icc 2 d) (fun j => applyMat A (w j))]
  have hsum_ub : ∑ j ∈ Finset.Icc 2 d, ‖applyMat A (w j)‖ ≤
      Real.sqrt (rho * (1 + deltaM)) * (‖h‖ + eta) := by
    have hT0_le : ‖projCoords T0 (applyMat D.transpose h)‖ ≤ ‖h‖ := by
      calc ‖projCoords T0 (applyMat D.transpose h)‖
          ≤ ‖applyMat D.transpose h‖ := norm_projCoords_le _ _
        _ = ‖h‖ := tightFrame_isometry hD h
    calc ∑ j ∈ Finset.Icc 2 d, ‖applyMat A (w j)‖
        ≤ ∑ j ∈ Finset.Icc 2 d,
            Real.sqrt (1 + deltaM) * ‖projCoords (T j) (applyMat D.transpose h)‖ :=
          Finset.sum_le_sum hw_ub
      _ = Real.sqrt (1 + deltaM) *
            ∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) (applyMat D.transpose h)‖ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt (1 + deltaM) *
            (Real.sqrt rho * (‖projCoords T0 (applyMat D.transpose h)‖ + eta)) := by
          gcongr
      _ ≤ Real.sqrt (1 + deltaM) * (Real.sqrt rho * (‖h‖ + eta)) := by
          gcongr
      _ = Real.sqrt (rho * (1 + deltaM)) * (‖h‖ + eta) := by
          rw [Real.sqrt_mul (div_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg M))]
          ring
  linarith

theorem prove_claim_7 : claim_7 := by
  intro n d m s M hs hM D A f z eps f_hat T0 T hD heps hz hp1 htop h hpart T01 rho eta
  have htail : ∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) (applyMat D.transpose h)‖ ≤
      Real.sqrt rho * (‖projCoords T0 (applyMat D.transpose h)‖ + eta) := by
    rw [← tail_sum_eq_Icc hM hpart]
    exact prove_claim_4 n d m s M hs hM D A f z eps f_hat T0 T hD heps hz hp1 htop hpart
  have hnorm_sq : ‖h‖ ^ 2 = ‖projCoords T01 (applyMat D.transpose h)‖ ^ 2 +
      ‖projCoords T01ᶜ (applyMat D.transpose h)‖ ^ 2 := by
    rw [← tightFrame_isometry hD h]
    exact norm_sq_split T01 (applyMat D.transpose h)
  have hfirst : ‖projCoords T01 (applyMat D.transpose h)‖ ^ 2 ≤
      ‖h‖ * ‖applyMat D (projCoords T01 (applyMat D.transpose h))‖ := by
    rw [← inner_projCoords_tightFrame D T01 h]
    exact real_inner_le_norm _ _
  have hcompl_eq : T01ᶜ = (Finset.Icc 2 d).biUnion T := by
    ext k
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, T01]
    constructor
    · intro hk
      push Not at hk
      have hkC : k ∈ (Finset.Icc 1 d).biUnion T := by
        rw [tail_biUnion_eq_compl hM hpart]; exact Finset.mem_compl.mpr hk.1
      simp only [Finset.mem_biUnion, Finset.mem_Icc] at hkC
      rcases hkC with ⟨j, ⟨hj1, hjd⟩, hkj⟩
      have hne1 : j ≠ 1 := fun h1 => hk.2 (h1 ▸ hkj)
      exact ⟨j, ⟨by omega, hjd⟩, hkj⟩
    · rintro ⟨j, ⟨hj2, _⟩, hkj⟩
      push Not
      exact ⟨Finset.disjoint_right.mp (hpart.1 j (by omega)) hkj,
             Finset.disjoint_right.mp (hpart.2.1 1 j le_rfl (by omega) (by omega)) hkj⟩
  have hcompl_norm : ‖projCoords T01ᶜ (applyMat D.transpose h)‖ ≤
      ∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) (applyMat D.transpose h)‖ := by
    have hsum_sq : ‖projCoords T01ᶜ (applyMat D.transpose h)‖ ^ 2 =
        ∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) (applyMat D.transpose h)‖ ^ 2 := by
      simp_rw [norm_sq_projCoords, hcompl_eq]
      refine Finset.sum_biUnion fun a ha b hb hab => ?_
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      exact hpart.2.1 a b (by omega) (by omega) hab
    have hle_sq : ∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) (applyMat D.transpose h)‖ ^ 2 ≤
        (∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) (applyMat D.transpose h)‖) ^ 2 := by
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg _)
    have hnn : 0 ≤ ∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) (applyMat D.transpose h)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    nlinarith [norm_nonneg (projCoords T01ᶜ (applyMat D.transpose h))]
  have hsecond : ‖projCoords T01ᶜ (applyMat D.transpose h)‖ ^ 2 ≤
      rho * (‖projCoords T0 (applyMat D.transpose h)‖ + eta) ^ 2 := by
    have hle : ‖projCoords T01ᶜ (applyMat D.transpose h)‖ ≤
        Real.sqrt rho * (‖projCoords T0 (applyMat D.transpose h)‖ + eta) :=
      le_trans hcompl_norm htail
    have hrho_nn : 0 ≤ rho := div_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg M)
    have hsq : (Real.sqrt rho * (‖projCoords T0 (applyMat D.transpose h)‖ + eta)) ^ 2 =
        rho * (‖projCoords T0 (applyMat D.transpose h)‖ + eta) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrho_nn]
    have hrhs_nn : 0 ≤ Real.sqrt rho * (‖projCoords T0 (applyMat D.transpose h)‖ + eta) := by
      refine mul_nonneg (Real.sqrt_nonneg _) ?_
      have heta_nn : 0 ≤ eta := div_nonneg (mul_nonneg (by norm_num) (l1Norm_nonneg _))
        (Real.sqrt_nonneg _)
      linarith [norm_nonneg (projCoords T0 (applyMat D.transpose h))]
    nlinarith [norm_nonneg (projCoords T01ᶜ (applyMat D.transpose h))]
  linarith

-- ============================================================================
-- Part 5: Theorem 1.4 (thm:main) via corrected M = s polarization proof
-- ============================================================================

private lemma drip_inner_bound {m n d s : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {D : Matrix (Fin n) (Fin d) ℝ} {delta : ℝ}
    (hdelta : 0 ≤ delta) (hdrip : hasDRIP A D (2 * s) delta)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : inSigma D s u) (hv : inSigma D s v) :
    |inner ℝ (applyMat A u) (applyMat A v) - inner ℝ u v| ≤ delta * ‖u‖ * ‖v‖ := by
  have hadd_mem : ∀ {x y : EuclideanSpace ℝ (Fin n)},
      inSigma D s x → inSigma D s y → inSigma D (2 * s) (x + y) := by
    rintro x y ⟨cx, hcx, rfl⟩ ⟨cy, hcy, rfl⟩
    refine ⟨cx + cy, ?_, (applyMat_add D cx cy).symm⟩
    have hsub : Finset.univ.filter (fun i : Fin d => (cx + cy) i ≠ 0) ⊆
        Finset.univ.filter (fun i : Fin d => cx i ≠ 0) ∪
        Finset.univ.filter (fun i : Fin d => cy i ≠ 0) := by
      intro i hi
      have hne : cx i + cy i ≠ 0 := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnot
      push Not at hnot
      exact hne (by simp [hnot.1, hnot.2])
    calc (Finset.univ.filter (fun i : Fin d => (cx + cy) i ≠ 0)).card
        ≤ (Finset.univ.filter (fun i : Fin d => cx i ≠ 0) ∪
            Finset.univ.filter (fun i : Fin d => cy i ≠ 0)).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun i : Fin d => cx i ≠ 0)).card +
            (Finset.univ.filter (fun i : Fin d => cy i ≠ 0)).card := Finset.card_union_le _ _
      _ ≤ s + s := Nat.add_le_add hcx hcy
      _ = 2 * s := by ring
  have hsmul_mem : ∀ {x : EuclideanSpace ℝ (Fin n)} (t : ℝ),
      inSigma D s x → inSigma D s (t • x) := by
    rintro x t ⟨cx, hcx, rfl⟩
    refine ⟨t • cx, ?_, (applyMat_smul D t cx).symm⟩
    refine le_trans (Finset.card_le_card ?_) hcx
    intro i hi
    have hne : t * cx i ≠ 0 := by
      simpa [Finset.mem_filter, PiLp.smul_apply, smul_eq_mul] using hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact right_ne_zero_of_mul hne
  by_cases hu0 : u = 0
  · subst hu0; simp [applyMat_zero]
  by_cases hv0 : v = 0
  · subst hv0; simp [applyMat_zero]
  have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u' := (‖u‖⁻¹) • u
  let v' := (‖v‖⁻¹) • v
  have hu'_norm : ‖u'‖ = 1 := by simp [u', norm_smul, hup.ne']
  have hv'_norm : ‖v'‖ = 1 := by simp [v', norm_smul, hvp.ne']
  have hplus := hdrip (u' + v') (hadd_mem (hsmul_mem _ hu) (hsmul_mem _ hv))
  have hminus := hdrip (u' - v') (by
    rw [sub_eq_add_neg]; exact hadd_mem (hsmul_mem _ hu) (by
      rw [← neg_one_smul ℝ v']; exact hsmul_mem _ (hsmul_mem _ hv)))
  have hpolA : 4 * inner ℝ (applyMat A u') (applyMat A v') =
      ‖applyMat A (u' + v')‖ ^ 2 - ‖applyMat A (u' - v')‖ ^ 2 := by
    rw [applyMat_add, applyMat_sub, norm_add_sq_real, norm_sub_sq_real]; ring
  have hpol : 4 * inner ℝ u' v' = ‖u' + v'‖ ^ 2 - ‖u' - v'‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hpar : ‖u' + v'‖ ^ 2 + ‖u' - v'‖ ^ 2 = 4 := by
    rw [norm_add_sq_real, norm_sub_sq_real, hu'_norm, hv'_norm]; ring
  have hunit : |inner ℝ (applyMat A u') (applyMat A v') - inner ℝ u' v'| ≤ delta := by
    have hp1 := hplus.1; have hp2 := hplus.2; have hm1 := hminus.1; have hm2 := hminus.2
    rw [abs_le]
    constructor <;> nlinarith
  have hscale : inner ℝ (applyMat A u') (applyMat A v') - inner ℝ u' v' =
      (‖u‖ * ‖v‖)⁻¹ * (inner ℝ (applyMat A u) (applyMat A v) - inner ℝ u v) := by
    simp only [u', v', applyMat_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hscale, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hup hvp))] at hunit
  have hprod : 0 < ‖u‖ * ‖v‖ := mul_pos hup hvp
  calc |inner ℝ (applyMat A u) (applyMat A v) - inner ℝ u v|
      = (‖u‖ * ‖v‖) * ((‖u‖ * ‖v‖)⁻¹ *
          |inner ℝ (applyMat A u) (applyMat A v) - inner ℝ u v|) := by field_simp
    _ ≤ (‖u‖ * ‖v‖) * delta := mul_le_mul_of_nonneg_left hunit hprod.le
    _ = delta * ‖u‖ * ‖v‖ := by ring

/-- Generalized Theorem 1.4 holding for all 0 <= delta < sqrt(2) - 1. -/
private lemma main_recovery_of_drip {n d m s : ℕ} (hs : 0 < s)
    {D : Matrix (Fin n) (Fin d) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {delta : ℝ} (hdelta0 : 0 ≤ delta) (hdelta1 : delta < Real.sqrt 2 - 1)
    {f : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin m)}
    {eps : ℝ} {f_hat : EuclideanSpace ℝ (Fin n)} {fs : EuclideanSpace ℝ (Fin d)}
    (hD : isTightFrame D) (hdrip : hasDRIP A D (2 * s) delta)
    (heps : 0 ≤ eps) (hz : ‖z‖ ≤ eps)
    (hp1 : isP1Minimizer A D (applyMat A f + z) eps f_hat)
    (hfs : isBestSparseApprox (applyMat D.transpose f) s fs) :
    ‖f_hat - f‖ ≤
      (4 * Real.sqrt (1 + delta) / (1 - (1 + Real.sqrt 2) * delta)) * eps +
      (2 * (1 + (Real.sqrt 2 - 1) * delta) / (1 - (1 + Real.sqrt 2) * delta)) *
        (l1Norm (applyMat D.transpose f - fs) / Real.sqrt s) := by
  have hden : 0 < 1 - (1 + Real.sqrt 2) * delta := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hprod : (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = 1 := by linarith
    have hpos : 0 < 1 + Real.sqrt 2 := by positivity
    nlinarith
  rcases exists_bestSparseApprox_topK (applyMat D.transpose f) fs hfs with ⟨T0, htop, htail_eq⟩
  rcases exists_tailPartition hs T0 (applyMat D.transpose (f - f_hat)) with ⟨T, hpart⟩
  let h := f - f_hat
  let T01 := T0 ∪ T 1
  let eta := 2 * l1Norm (projCoords T0ᶜ (applyMat D.transpose f)) / Real.sqrt s
  have heta_eq : eta = 2 * l1Norm (applyMat D.transpose f - fs) / Real.sqrt s := by
    simp only [eta, htail_eq]
  have heta_nn : 0 ≤ eta :=
    div_nonneg (mul_nonneg (by norm_num) (l1Norm_nonneg _)) (Real.sqrt_nonneg _)
  have htail_sum : ∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) (applyMat D.transpose h)‖ ≤
      ‖projCoords T0 (applyMat D.transpose h)‖ + eta := by
    have h4 := prove_claim_4 n d m s s hs hs D A f z eps f_hat T0 T hD heps hz hp1 htop hpart
    rw [tail_sum_eq_Icc hs hpart] at h4
    have hrho : (s : ℝ) / (s : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hs.ne')
    simpa [hrho, eta, h] using h4
  have hdecomp := tightFrame_tail_decomp hD hs hpart
  let u0 := applyMat D (projCoords T0 (applyMat D.transpose h))
  let u1 := applyMat D (projCoords (T 1) (applyMat D.transpose h))
  let u := applyMat D (projCoords T01 (applyMat D.transpose h))
  let w : ℕ → EuclideanSpace ℝ (Fin n) := fun j =>
    applyMat D (projCoords (T j) (applyMat D.transpose h))
  have hdisj01 : Disjoint T0 (T 1) := hpart.1 1 le_rfl
  have hu_split : u = u0 + u1 := by
    show applyMat D (projCoords (T0 ∪ T 1) _) = _
    rw [projCoords_union_of_disjoint hdisj01, applyMat_add]
  have hu0_mem : inSigma D s u0 :=
    ⟨projCoords T0 (applyMat D.transpose h),
      le_trans (projCoords_isSparse _ _) (by rw [htop.1]; exact Nat.min_le_left s d), rfl⟩
  have hu1_mem : inSigma D s u1 :=
    ⟨projCoords (T 1) (applyMat D.transpose h),
      le_trans (projCoords_isSparse _ _) (hpart.2.2.2.1 1 le_rfl), rfl⟩
  have hu_mem : inSigma D (2 * s) u := by
    refine ⟨projCoords T01 (applyMat D.transpose h), le_trans (projCoords_isSparse _ _) ?_, rfl⟩
    calc (T0 ∪ T 1).card ≤ T0.card + (T 1).card := Finset.card_union_le _ _
      _ ≤ s + s := Nat.add_le_add (by rw [htop.1]; exact Nat.min_le_left s d) (hpart.2.2.2.1 1 le_rfl)
      _ = 2 * s := by ring
  have hw_mem : ∀ j ∈ Finset.Icc 2 d, inSigma D s (w j) := by
    intro j hj; simp only [Finset.mem_Icc] at hj
    exact ⟨projCoords (T j) (applyMat D.transpose h),
      le_trans (projCoords_isSparse _ _) (hpart.2.2.2.1 j (by omega)), rfl⟩
  have hnorm_u : ‖u‖ ≤ ‖projCoords T01 (applyMat D.transpose h)‖ :=
    tightFrame_norm_applyMat_le hD _
  have hnorm_u0 : ‖u0‖ ≤ ‖projCoords T0 (applyMat D.transpose h)‖ :=
    tightFrame_norm_applyMat_le hD _
  have hnorm_u1 : ‖u1‖ ≤ ‖projCoords (T 1) (applyMat D.transpose h)‖ :=
    tightFrame_norm_applyMat_le hD _
  have hnorm_u01_sum : ‖u0‖ + ‖u1‖ ≤ Real.sqrt 2 * ‖projCoords T01 (applyMat D.transpose h)‖ := by
    have hsq := norm_sq_projCoords_union hdisj01 (applyMat D.transpose h)
    have hsq2 : (‖u0‖ + ‖u1‖) ^ 2 ≤
        (Real.sqrt 2 * ‖projCoords T01 (applyMat D.transpose h)‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have h0sq : ‖u0‖ ^ 2 ≤ ‖projCoords T0 (applyMat D.transpose h)‖ ^ 2 := by
        nlinarith [norm_nonneg u0]
      have h1sq : ‖u1‖ ^ 2 ≤ ‖projCoords (T 1) (applyMat D.transpose h)‖ ^ 2 := by
        nlinarith [norm_nonneg u1]
      have h2ab : (‖u0‖ + ‖u1‖) ^ 2 ≤ 2 * (‖u0‖ ^ 2 + ‖u1‖ ^ 2) := by
        nlinarith [sq_nonneg (‖u0‖ - ‖u1‖)]
      have : ‖projCoords T01 (applyMat D.transpose h)‖ ^ 2 =
          ‖projCoords T0 (applyMat D.transpose h)‖ ^ 2 +
          ‖projCoords (T 1) (applyMat D.transpose h)‖ ^ 2 := hsq
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt 2 * ‖projCoords T01 (applyMat D.transpose h)‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg u0, norm_nonneg u1]
  have hT0_le_T01 : ‖projCoords T0 (applyMat D.transpose h)‖ ≤
      ‖projCoords T01 (applyMat D.transpose h)‖ := by
    have hsq := norm_sq_projCoords_union hdisj01 (applyMat D.transpose h)
    have : ‖projCoords T0 (applyMat D.transpose h)‖ ^ 2 ≤
        ‖projCoords T01 (applyMat D.transpose h)‖ ^ 2 := by
      show ‖projCoords T0 (applyMat D.transpose h)‖ ^ 2 ≤
        ‖projCoords (T0 ∪ T 1) (applyMat D.transpose h)‖ ^ 2
      linarith [sq_nonneg ‖projCoords (T 1) (applyMat D.transpose h)‖]
    nlinarith [norm_nonneg (projCoords T0 (applyMat D.transpose h)),
      norm_nonneg (projCoords T01 (applyMat D.transpose h))]
  have hsum_w_le : ∑ j ∈ Finset.Icc 2 d, ‖w j‖ ≤
      ‖projCoords T01 (applyMat D.transpose h)‖ + eta := by
    calc ∑ j ∈ Finset.Icc 2 d, ‖w j‖
        ≤ ∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) (applyMat D.transpose h)‖ :=
          Finset.sum_le_sum fun j _ => tightFrame_norm_applyMat_le hD _
      _ ≤ ‖projCoords T0 (applyMat D.transpose h)‖ + eta := htail_sum
      _ ≤ ‖projCoords T01 (applyMat D.transpose h)‖ + eta := by linarith
  -- Polarization identity: <Ah, Au> = ||D_{T01}^* h||^2 + (||Au||^2 - ||u||^2) + tail cross terms
  have htail_eq_hu : ∑ j ∈ Finset.Icc 2 d, w j = h - u := by
    have : h = u + ∑ j ∈ Finset.Icc 2 d, w j := hdecomp
    rw [this]; abel
  have hinner_decomp : inner ℝ (applyMat A h) (applyMat A u) =
      ‖projCoords T01 (applyMat D.transpose h)‖ ^ 2 +
      (‖applyMat A u‖ ^ 2 - ‖u‖ ^ 2) +
      ∑ j ∈ Finset.Icc 2 d, (inner ℝ (applyMat A (w j)) (applyMat A u) - inner ℝ (w j) u) := by
    have hAh_eq : applyMat A h = applyMat A u + ∑ j ∈ Finset.Icc 2 d, applyMat A (w j) := by
      have : h = u + ∑ j ∈ Finset.Icc 2 d, w j := hdecomp
      rw [this, applyMat_add, applyMat_sum]
    have hstep1 : inner ℝ (applyMat A h) (applyMat A u) =
        ‖applyMat A u‖ ^ 2 + ∑ j ∈ Finset.Icc 2 d, inner ℝ (applyMat A (w j)) (applyMat A u) := by
      rw [hAh_eq, inner_add_left, real_inner_self_eq_norm_sq, sum_inner]
    have hstep2 : ∑ j ∈ Finset.Icc 2 d, inner ℝ (w j) u =
        ‖projCoords T01 (applyMat D.transpose h)‖ ^ 2 - ‖u‖ ^ 2 := by
      rw [← sum_inner, htail_eq_hu, inner_sub_left, real_inner_self_eq_norm_sq,
        inner_projCoords_tightFrame D T01 h]
    rw [Finset.sum_sub_distrib, hstep1, hstep2]
    ring
  have hinner_ub : inner ℝ (applyMat A h) (applyMat A u) ≤
      2 * eps * Real.sqrt (1 + delta) * ‖projCoords T01 (applyMat D.transpose h)‖ := by
    have htube : ‖applyMat A h‖ ≤ 2 * eps := prove_claim_5 n d m D A f z eps f_hat heps hz hp1
    have hAu_ub : ‖applyMat A u‖ ≤ Real.sqrt (1 + delta) * ‖u‖ := by
      have hsq := (hdrip u hu_mem).2
      have h1 : (Real.sqrt (1 + delta) * ‖u‖) ^ 2 = (1 + delta) * ‖u‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hnn : 0 ≤ Real.sqrt (1 + delta) * ‖u‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      nlinarith [norm_nonneg (applyMat A u)]
    calc inner ℝ (applyMat A h) (applyMat A u)
        ≤ ‖applyMat A h‖ * ‖applyMat A u‖ := real_inner_le_norm _ _
      _ ≤ (2 * eps) * (Real.sqrt (1 + delta) * ‖u‖) :=
          mul_le_mul htube hAu_ub (norm_nonneg _) (by linarith)
      _ ≤ (2 * eps) * (Real.sqrt (1 + delta) * ‖projCoords T01 (applyMat D.transpose h)‖) := by
          gcongr
      _ = 2 * eps * Real.sqrt (1 + delta) * ‖projCoords T01 (applyMat D.transpose h)‖ := by ring
  have hself_lb : -(delta * ‖projCoords T01 (applyMat D.transpose h)‖ ^ 2) ≤
      ‖applyMat A u‖ ^ 2 - ‖u‖ ^ 2 := by
    have h1 : -(delta * ‖u‖ ^ 2) ≤ ‖applyMat A u‖ ^ 2 - ‖u‖ ^ 2 := by
      linarith [(hdrip u hu_mem).1]
    have h2 : ‖u‖ ^ 2 ≤ ‖projCoords T01 (applyMat D.transpose h)‖ ^ 2 := by
      nlinarith [norm_nonneg u]
    nlinarith
  have hcross_lb : -(delta * Real.sqrt 2 * ‖projCoords T01 (applyMat D.transpose h)‖ *
        (‖projCoords T01 (applyMat D.transpose h)‖ + eta)) ≤
      ∑ j ∈ Finset.Icc 2 d, (inner ℝ (applyMat A (w j)) (applyMat A u) - inner ℝ (w j) u) := by
    have hterm : ∀ j ∈ Finset.Icc 2 d,
        -(delta * (‖u0‖ + ‖u1‖) * ‖w j‖) ≤
        inner ℝ (applyMat A (w j)) (applyMat A u) - inner ℝ (w j) u := by
      intro j hj
      have hb0 := drip_inner_bound hdelta0 hdrip (hw_mem j hj) hu0_mem
      have hb1 := drip_inner_bound hdelta0 hdrip (hw_mem j hj) hu1_mem
      have hsplit : inner ℝ (applyMat A (w j)) (applyMat A u) - inner ℝ (w j) u =
          (inner ℝ (applyMat A (w j)) (applyMat A u0) - inner ℝ (w j) u0) +
          (inner ℝ (applyMat A (w j)) (applyMat A u1) - inner ℝ (w j) u1) := by
        rw [hu_split, applyMat_add, inner_add_right, inner_add_right]; ring
      rw [hsplit]
      rw [abs_le] at hb0 hb1
      linarith [hb0.1, hb1.1]
    have ht_nn : 0 ≤ ‖projCoords T01 (applyMat D.transpose h)‖ := norm_nonneg _
    have ht_eta_nn : 0 ≤ ‖projCoords T01 (applyMat D.transpose h)‖ + eta :=
      add_nonneg ht_nn heta_nn
    have hdu_nn : 0 ≤ delta * (‖u0‖ + ‖u1‖) :=
      mul_nonneg hdelta0 (add_nonneg (norm_nonneg _) (norm_nonneg _))
    calc -(delta * Real.sqrt 2 * ‖projCoords T01 (applyMat D.transpose h)‖ *
            (‖projCoords T01 (applyMat D.transpose h)‖ + eta))
        ≤ -(delta * (‖u0‖ + ‖u1‖) *
            (‖projCoords T01 (applyMat D.transpose h)‖ + eta)) := by
          refine neg_le_neg (mul_le_mul_of_nonneg_right ?_ ht_eta_nn)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hnorm_u01_sum hdelta0
      _ ≤ -(delta * (‖u0‖ + ‖u1‖) * ∑ j ∈ Finset.Icc 2 d, ‖w j‖) := by
          exact neg_le_neg (mul_le_mul_of_nonneg_left hsum_w_le hdu_nn)
      _ = ∑ j ∈ Finset.Icc 2 d, -(delta * (‖u0‖ + ‖u1‖) * ‖w j‖) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      _ ≤ ∑ j ∈ Finset.Icc 2 d, (inner ℝ (applyMat A (w j)) (applyMat A u) - inner ℝ (w j) u) :=
          Finset.sum_le_sum hterm
  -- Key bound on ||D_{T01}^* h||
  have hT01_bound : (1 - (1 + Real.sqrt 2) * delta) * ‖projCoords T01 (applyMat D.transpose h)‖ ≤
      2 * Real.sqrt (1 + delta) * eps + Real.sqrt 2 * delta * eta := by
    let t := ‖projCoords T01 (applyMat D.transpose h)‖
    by_cases ht : t = 0
    · change (1 - (1 + Real.sqrt 2) * delta) * t ≤ _
      rw [ht, mul_zero]
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) heps)
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hdelta0) heta_nn)
    · have htp : 0 < t := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht)
      have hcomb : t ^ 2 - delta * t ^ 2 - delta * Real.sqrt 2 * t * (t + eta) ≤
          2 * eps * Real.sqrt (1 + delta) * t := by
        have ht_eq : ‖projCoords T01 (applyMat D.transpose h)‖ = t := rfl
        rw [ht_eq] at hinner_decomp hself_lb hcross_lb hinner_ub
        linarith
      have hquad : t * ((1 - (1 + Real.sqrt 2) * delta) * t) ≤
          t * (2 * Real.sqrt (1 + delta) * eps + Real.sqrt 2 * delta * eta) := by
        have hl : t * ((1 - (1 + Real.sqrt 2) * delta) * t) =
            t ^ 2 - delta * t ^ 2 - delta * Real.sqrt 2 * t * (t + eta) +
            Real.sqrt 2 * delta * eta * t := by ring
        have hr : t * (2 * Real.sqrt (1 + delta) * eps + Real.sqrt 2 * delta * eta) =
            2 * eps * Real.sqrt (1 + delta) * t + Real.sqrt 2 * delta * eta * t := by ring
        linarith
      exact le_of_mul_le_mul_left hquad htp
  -- Relate ||h|| <= 2 ||D_{T01}^* h|| + eta
  have hh_le : ‖h‖ ≤ 2 * ‖projCoords T01 (applyMat D.transpose h)‖ + eta := by
    have hnorm_sq : ‖h‖ ^ 2 = ‖projCoords T01 (applyMat D.transpose h)‖ ^ 2 +
        ‖projCoords T01ᶜ (applyMat D.transpose h)‖ ^ 2 := by
      rw [← tightFrame_isometry hD h]
      exact norm_sq_split T01 (applyMat D.transpose h)
    have hcompl_eq : T01ᶜ = (Finset.Icc 2 d).biUnion T := by
      ext k
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, T01]
      constructor
      · intro hk
        push Not at hk
        have hkC : k ∈ (Finset.Icc 1 d).biUnion T := by
          rw [tail_biUnion_eq_compl hs hpart]; exact Finset.mem_compl.mpr hk.1
        simp only [Finset.mem_biUnion, Finset.mem_Icc] at hkC
        rcases hkC with ⟨j, ⟨hj1, hjd⟩, hkj⟩
        have hne1 : j ≠ 1 := fun h1 => hk.2 (h1 ▸ hkj)
        exact ⟨j, ⟨by omega, hjd⟩, hkj⟩
      · rintro ⟨j, ⟨hj2, _⟩, hkj⟩
        push Not
        exact ⟨Finset.disjoint_right.mp (hpart.1 j (by omega)) hkj,
               Finset.disjoint_right.mp (hpart.2.1 1 j le_rfl (by omega) (by omega)) hkj⟩
    have hcompl_le : ‖projCoords T01ᶜ (applyMat D.transpose h)‖ ≤
        ‖projCoords T01 (applyMat D.transpose h)‖ + eta := by
      have hsum_sq : ‖projCoords T01ᶜ (applyMat D.transpose h)‖ ^ 2 =
          ∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) (applyMat D.transpose h)‖ ^ 2 := by
        simp_rw [norm_sq_projCoords, hcompl_eq]
        refine Finset.sum_biUnion fun a ha b hb hab => ?_
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        exact hpart.2.1 a b (by omega) (by omega) hab
      have hle_sq := Finset.sum_sq_le_sq_sum_of_nonneg
        (s := Finset.Icc 2 d) (f := fun j => ‖projCoords (T j) (applyMat D.transpose h)‖)
        (fun _ _ => norm_nonneg _)
      have hnn : 0 ≤ ∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) (applyMat D.transpose h)‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hle1 : ‖projCoords T01ᶜ (applyMat D.transpose h)‖ ≤
          ∑ j ∈ Finset.Icc 2 d, ‖projCoords (T j) (applyMat D.transpose h)‖ :=
        le_of_sq_le_sq (by linarith [hsum_sq, hle_sq]) hnn
      linarith
    have hle_sum : ‖h‖ ≤ ‖projCoords T01 (applyMat D.transpose h)‖ +
        ‖projCoords T01ᶜ (applyMat D.transpose h)‖ := by
      have hsq_le : ‖h‖ ^ 2 ≤ (‖projCoords T01 (applyMat D.transpose h)‖ +
          ‖projCoords T01ᶜ (applyMat D.transpose h)‖) ^ 2 := by
        have hprod_nn : 0 ≤ 2 * ‖projCoords T01 (applyMat D.transpose h)‖ *
            ‖projCoords T01ᶜ (applyMat D.transpose h)‖ := by positivity
        linarith [hnorm_sq]
      exact le_of_sq_le_sq hsq_le (by positivity)
    linarith
  have hrev : ‖f_hat - f‖ = ‖h‖ := by simp [h, norm_sub_rev]
  rw [hrev]
  have hfrac : ‖projCoords T01 (applyMat D.transpose h)‖ ≤
      (2 * Real.sqrt (1 + delta) * eps + Real.sqrt 2 * delta * eta) /
      (1 - (1 + Real.sqrt 2) * delta) := by
    rw [le_div_iff₀ hden]; linarith
  calc ‖h‖ ≤ 2 * ((2 * Real.sqrt (1 + delta) * eps + Real.sqrt 2 * delta * eta) /
          (1 - (1 + Real.sqrt 2) * delta)) + eta := by linarith
    _ = (4 * Real.sqrt (1 + delta) / (1 - (1 + Real.sqrt 2) * delta)) * eps +
          (2 * (1 + (Real.sqrt 2 - 1) * delta) / (1 - (1 + Real.sqrt 2) * delta)) *
            (l1Norm (applyMat D.transpose f - fs) / Real.sqrt s) := by
        rw [heta_eq]
        have hsq_s_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)).ne'
        have hden_ne : 1 - (1 + Real.sqrt 2) * delta ≠ 0 := hden.ne'
        have hclear : ∀ (d0 rs a L e : ℝ), d0 ≠ 0 → rs ≠ 0 →
            d0 = 1 - (1 + Real.sqrt 2) * delta →
            2 * ((2 * a * e + Real.sqrt 2 * delta * (2 * L / rs)) / d0) + 2 * L / rs =
            (4 * a / d0) * e + (2 * (1 + (Real.sqrt 2 - 1) * delta) / d0) * (L / rs) := by
          intro d0 rs a L e hd0 hrs hdeq
          field_simp [hd0, hrs]
          rw [hdeq]
          ring
        exact hclear _ _ _ _ _ hden_ne hsq_s_ne rfl

theorem prove_claim_2 : claim_2 := by
  intro delta hdelta0 hdelta8
  have hlt : delta < Real.sqrt 2 - 1 := by
    have : (141 / 100 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hden : 0 < 1 - (1 + Real.sqrt 2) * delta := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hprod : (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = 1 := by linarith
    have hpos : 0 < 1 + Real.sqrt 2 := by positivity
    nlinarith
  refine ⟨4 * Real.sqrt (1 + delta) / (1 - (1 + Real.sqrt 2) * delta),
    2 * (1 + (Real.sqrt 2 - 1) * delta) / (1 - (1 + Real.sqrt 2) * delta),
    div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hden.le,
    div_nonneg (mul_nonneg (by norm_num) (by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      nlinarith)) hden.le,
    ?_⟩
  intro n d m s hs D A f z eps f_hat fs hD hdrip heps hz hp1 hfs
  rw [show 2 * (1 + (Real.sqrt 2 - 1) * delta) / (1 - (1 + Real.sqrt 2) * delta) *
      l1Norm (applyMat D.transpose f - fs) / Real.sqrt s =
      2 * (1 + (Real.sqrt 2 - 1) * delta) / (1 - (1 + Real.sqrt 2) * delta) *
      (l1Norm (applyMat D.transpose f - fs) / Real.sqrt s) by ring]
  exact main_recovery_of_drip hs hdelta0 hlt hD hdrip heps hz hp1 hfs

-- ============================================================================
-- Part 6: Theorem 1.2 (thm:Gauss) via Gaussian D-RIP and Covering Nets
-- ============================================================================

private lemma chi_sq_mgf_single {v : NNReal} (hv : 0 < v) {t : ℝ} (ht : 2 * (v : ℝ) * t < 1) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * x ^ 2)) ∂(ProbabilityTheory.gaussianReal 0 v) =
      ENNReal.ofReal ((1 - 2 * (v : ℝ) * t) ^ (-(1 / 2 : ℝ))) := by
  have hvne : v ≠ 0 := hv.ne'
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hvne,
    MeasureTheory.lintegral_withDensity_eq_lintegral_mul _
      (ProbabilityTheory.measurable_gaussianPDF 0 v)
      (by fun_prop)]
  have hpdf : ∀ x : ℝ,
      ProbabilityTheory.gaussianPDF 0 v x * ENNReal.ofReal (Real.exp (t * x ^ 2)) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-((1 - 2 * (v : ℝ) * t) / (2 * (v : ℝ))) * x ^ 2)) := by
    intro x
    simp only [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 2
    have hvp : (0 : ℝ) < (v : ℝ) := hv
    field_simp
    ring
  have hpdf' : ∀ x : ℝ,
      (ProbabilityTheory.gaussianPDF 0 v * fun x => ENNReal.ofReal (Real.exp (t * x ^ 2))) x =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-((1 - 2 * (v : ℝ) * t) / (2 * (v : ℝ))) * x ^ 2)) := hpdf
  rw [MeasureTheory.lintegral_congr hpdf']
  have hb : 0 < (1 - 2 * (v : ℝ) * t) / (2 * (v : ℝ)) := by
    have hvp : (0 : ℝ) < (v : ℝ) := hv
    exact div_pos (by linarith) (by linarith)
  have hint : MeasureTheory.Integrable (fun x : ℝ =>
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
      Real.exp (-((1 - 2 * (v : ℝ) * t) / (2 * (v : ℝ))) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x => by positivity)]
  congr 1
  rw [MeasureTheory.integral_const_mul, integral_gaussian]
  have hvp : (0 : ℝ) < (v : ℝ) := hv
  have h1t : 0 < 1 - 2 * (v : ℝ) * t := by linarith
  have hratio : Real.pi / ((1 - 2 * (v : ℝ) * t) / (2 * (v : ℝ))) =
      2 * Real.pi * (v : ℝ) / (1 - 2 * (v : ℝ) * t) := by field_simp
  rw [hratio, Real.sqrt_div (by positivity), inv_mul_eq_div,
    div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne']
  rw [Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow]
  field_simp

private lemma gaussian_row_sum_law {Ω : Type} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {m n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : isGaussianMatrix P A)
    (i : Fin m) (q : EuclideanSpace ℝ (Fin n)) :
    ∀ S : Finset (Fin n),
      MeasureTheory.Measure.map (fun ω => ∑ j ∈ S, A ω i j * q j) P =
        ProbabilityTheory.gaussianReal 0
          (∑ j ∈ S, NNReal.mk ((q j) ^ 2 / (m : ℝ)) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))) := by
  classical
  let vj : Fin n → NNReal := fun j =>
    NNReal.mk ((q j) ^ 2 / (m : ℝ)) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  change ∀ S : Finset (Fin n),
    MeasureTheory.Measure.map (fun ω => ∑ j ∈ S, A ω i j * q j) P =
      ProbabilityTheory.gaussianReal 0 (∑ j ∈ S, vj j)
  have hmeas : ∀ j : Fin n, Measurable (fun ω => A ω i j * q j) := fun j =>
    (hA.1 i j).mul_const (q j)
  have hindep : ProbabilityTheory.iIndepFun (fun j : Fin n => fun ω => A ω i j * q j) P := by
    have hsub := hA.2.2.precomp (g := fun j : Fin n => (i, j))
      (fun a b h => by cases h; rfl)
    exact hsub.comp (fun j x => x * q j) (fun j => measurable_id.mul_const (q j))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ProbabilityTheory.gaussianReal_zero_var]
    exact (MeasureTheory.Measure.map_const P (0 : ℝ)).trans (by simp [MeasureTheory.measure_univ])
  | insert a S ha ih =>
    have ha_law : MeasureTheory.Measure.map (fun ω => A ω i a * q a) P =
        ProbabilityTheory.gaussianReal 0 (vj a) := by
      have hm1 := ProbabilityTheory.gaussianReal_map_mul_const
        (μ := 0) (v := 1 / (m : NNReal)) (q a)
      rw [← hA.2.1 i a,
        MeasureTheory.Measure.map_map (f := fun ω => A ω i a) (g := fun x => x * q a)
          (measurable_id.mul_const _) (hA.1 i a)] at hm1
      have hmu : q a * 0 = 0 := mul_zero _
      have hvar : (NNReal.mk (q a ^ 2) (sq_nonneg _) * (1 / (m : NNReal)) : NNReal) = vj a := by
        apply Subtype.ext; simp [vj, div_eq_mul_inv]
      rw [hmu, hvar] at hm1
      exact hm1
    have hind : ProbabilityTheory.IndepFun (fun ω => A ω i a * q a)
        (fun ω => ∑ j ∈ S, A ω i j * q j) P := by
      have h0 := (hindep.indepFun_finsetSum_of_notMem hmeas ha).symm
      convert h0 using 1
      ext ω; simp [Finset.sum_apply]
    have hadd := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun
      (m₁ := 0) (m₂ := 0) hind
      ⟨(hmeas a).aemeasurable, ha_law⟩
      ⟨(Finset.measurable_sum S fun j _ => hmeas j).aemeasurable, ih⟩
    have hfun : ((fun ω => A ω i a * q a) + fun ω => ∑ j ∈ S, A ω i j * q j) =
        (fun ω => ∑ j ∈ insert a S, A ω i j * q j) := by
      ext ω; exact (Finset.sum_insert ha).symm
    rw [hfun, zero_add, ← Finset.sum_insert ha] at hadd
    exact hadd

private lemma gaussian_row_indep_lintegral {Ω : Type} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {m n : ℕ}
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : isGaussianMatrix P A)
    (q : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ∀ S : Finset (Fin m),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, (applyMat (A ω) q i) ^ 2)) ∂P =
        ∏ i ∈ S, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (applyMat (A ω) q i) ^ 2)) ∂P := by
  classical
  have hrow_meas : ∀ i : Fin m, Measurable (fun ω => applyMat (A ω) q i) := by
    intro i
    have hfn : (fun ω => applyMat (A ω) q i) = (fun ω => ∑ j : Fin n, A ω i j * q j) := by
      ext ω; exact applyMat_apply (A ω) q i
    rw [hfn]
    exact Finset.measurable_sum _ fun j _ => (hA.1 i j).mul_const _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha, mul_add, Real.exp_add]
    have hmul_eq : ∀ ω,
        ENNReal.ofReal (Real.exp (t * (applyMat (A ω) q a) ^ 2) *
          Real.exp (t * ∑ i ∈ S, (applyMat (A ω) q i) ^ 2)) =
        ENNReal.ofReal (Real.exp (t * (applyMat (A ω) q a) ^ 2)) *
        ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, (applyMat (A ω) q i) ^ 2)) := fun ω =>
      ENNReal.ofReal_mul (Real.exp_pos _).le
    simp_rw [hmul_eq]
    let Ba : Finset (Fin m × Fin n) := Finset.univ.image (fun j : Fin n => (a, j))
    let BS : Finset (Fin m × Fin n) := S.biUnion (fun i => Finset.univ.image (fun j : Fin n => (i, j)))
    have hdisj : Disjoint Ba BS := by
      refine Finset.disjoint_left.mpr fun p hpa hpS => ?_
      simp only [Ba, BS, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion] at hpa hpS
      rcases hpa with ⟨ja, rfl⟩
      rcases hpS with ⟨i, hiS, ji, hEq⟩
      cases hEq
      exact ha hiS
    have hfin := hA.2.2.indepFun_finset Ba BS hdisj (fun p => hA.1 p.1 p.2)
    let fa : (Ba → ℝ) → ENNReal := fun g =>
      ENNReal.ofReal (Real.exp (t * (∑ j : Fin n,
        g ⟨(a, j), Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩ * q j) ^ 2))
    let fS : (BS → ℝ) → ENNReal := fun g =>
      ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, (∑ j : Fin n,
        if hi : i ∈ S then
          g ⟨(i, j), Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩⟩ * q j
        else 0) ^ 2))
    have hfa_meas : Measurable fa := by
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
      have hs : Measurable (fun g : Ba → ℝ => ∑ j : Fin n,
          g ⟨(a, j), Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩ * q j) :=
        Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply _).mul_const _
      exact measurable_const.mul (hs.pow_const 2)
    have hfS_meas : Measurable fS := by
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
      refine measurable_const.mul (Finset.measurable_sum S fun i hi => ?_)
      have hs : Measurable (fun g : BS → ℝ => ∑ j : Fin n,
          if h : i ∈ S then
            g ⟨(i, j), Finset.mem_biUnion.mpr ⟨i, h, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩⟩ * q j
          else 0) :=
        Finset.measurable_sum Finset.univ fun j _ => by
          simp only [hi, dite_true]; exact (measurable_pi_apply _).mul_const _
      exact hs.pow_const 2
    have hind_comp := hfin.comp hfa_meas hfS_meas
    have hfa_eq : (fa ∘ fun ω (i : Ba) => A ω i.1.1 i.1.2) =
        fun ω => ENNReal.ofReal (Real.exp (t * (applyMat (A ω) q a) ^ 2)) := by
      ext ω; simp [fa, applyMat_apply]
    have hfS_eq : (fS ∘ fun ω (i : BS) => A ω i.1.1 i.1.2) =
        fun ω => ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, (applyMat (A ω) q i) ^ 2)) := by
      ext ω
      simp only [Function.comp_apply, fS, applyMat_apply]
      congr 3
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [hi]
    rw [hfa_eq, hfS_eq] at hind_comp
    have hm1 : Measurable (fun ω => ENNReal.ofReal (Real.exp (t * (applyMat (A ω) q a) ^ 2))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul ((hrow_meas a).pow_const 2)))
    have hm2 : Measurable (fun ω => ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, (applyMat (A ω) q i) ^ 2))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (Finset.measurable_sum S fun i _ => (hrow_meas i).pow_const 2)))
    have hmul := ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      hm1 hm2 hind_comp
    simpa [Pi.mul_apply, Finset.prod_insert ha, ih] using hmul

private lemma gaussian_jl_tail {Ω : Type} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {m n : ℕ}
    (hm : 0 < m) {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : isGaussianMatrix P A)
    {q : EuclideanSpace ℝ (Fin n)} (hq : ‖q‖ = 1) {delta : ℝ}
    (hd0 : 0 < delta) (hd1 : delta < 1) :
    P.real {ω | delta < |‖applyMat (A ω) q‖ ^ 2 - 1|} ≤
      2 * Real.exp (-(m : ℝ) * delta ^ 2 / 8) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hv_eq : (∑ j : Fin n, NNReal.mk ((q j) ^ 2 / (m : ℝ))
      (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))) = 1 / (m : NNReal) := by
    apply NNReal.eq
    rw [NNReal.coe_sum, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
    simp only [NNReal.coe_mk]
    rw [← Finset.sum_div, ← norm_sq_eq_sum_sq, hq, one_pow]
  have hrow_law : ∀ i : Fin m,
      MeasureTheory.Measure.map (fun ω => applyMat (A ω) q i) P =
        ProbabilityTheory.gaussianReal 0 (1 / (m : NNReal)) := by
    intro i
    have hfn : (fun ω => applyMat (A ω) q i) = (fun ω => ∑ j : Fin n, A ω i j * q j) := by
      ext ω; exact applyMat_apply (A ω) q i
    rw [hfn, gaussian_row_sum_law hA i q Finset.univ, hv_eq]
  have hrow_meas : ∀ i : Fin m, Measurable (fun ω => applyMat (A ω) q i) := by
    intro i
    have hfn : (fun ω => applyMat (A ω) q i) = (fun ω => ∑ j : Fin n, A ω i j * q j) := by
      ext ω; exact applyMat_apply (A ω) q i
    rw [hfn]
    exact Finset.measurable_sum _ fun j _ => (hA.1 i j).mul_const _
  have hmgf : ∀ t : ℝ, 2 * t < (m : ℝ) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ‖applyMat (A ω) q‖ ^ 2)) ∂P =
        ENNReal.ofReal ((1 - 2 * t / (m : ℝ)) ^ (-(m : ℝ) / 2)) := by
    intro t ht
    have hnorm : ∀ ω, ‖applyMat (A ω) q‖ ^ 2 = ∑ i : Fin m, (applyMat (A ω) q i) ^ 2 :=
      fun ω => norm_sq_eq_sum_sq _
    simp_rw [hnorm]
    rw [gaussian_row_indep_lintegral hA q t Finset.univ]
    have hsingle : ∀ i : Fin m,
        ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (applyMat (A ω) q i) ^ 2)) ∂P =
          ENNReal.ofReal ((1 - 2 * t / (m : ℝ)) ^ (-(1 / 2 : ℝ))) := by
      intro i
      have hv_pos : (0 : NNReal) < 1 / (m : NNReal) := by
        exact_mod_cast div_pos one_pos hm_pos
      have ht' : 2 * ((1 / (m : NNReal) : NNReal) : ℝ) * t < 1 := by
        simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
        rw [show 2 * (1 / (m : ℝ)) * t = 2 * t / (m : ℝ) by ring, div_lt_one hm_pos]
        exact ht
      have hmap : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * x ^ 2))
            ∂(MeasureTheory.Measure.map (fun ω => applyMat (A ω) q i) P) =
          ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (applyMat (A ω) q i) ^ 2)) ∂P :=
        MeasureTheory.lintegral_map
          (ENNReal.measurable_ofReal.comp
            (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const 2))))
          (hrow_meas i)
      rw [← hmap, hrow_law i, chi_sq_mgf_single hv_pos ht']
      congr 2; push_cast; ring
    simp_rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbase_nn : 0 ≤ 1 - 2 * t / (m : ℝ) := by
      rw [sub_nonneg, div_le_one hm_pos]; linarith
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hbase_nn _)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
    congr 1; ring
  have hmeas_norm : Measurable (fun ω => ‖applyMat (A ω) q‖ ^ 2) := by
    have : (fun ω => ‖applyMat (A ω) q‖ ^ 2) = (fun ω => ∑ i : Fin m, (applyMat (A ω) q i) ^ 2) :=
      funext fun ω => norm_sq_eq_sum_sq _
    rw [this]
    exact Finset.measurable_sum _ fun i _ => (hrow_meas i).pow_const 2
  -- Upper tail: t = m * delta / (2 * (1 + delta))
  have hup : P.real {ω | 1 + delta ≤ ‖applyMat (A ω) q‖ ^ 2} ≤
      Real.exp (-(m : ℝ) * delta ^ 2 / 8) := by
    let t := (m : ℝ) * delta / (2 * (1 + delta))
    have ht_pos : 0 < t := by positivity
    have ht_lt : 2 * t < (m : ℝ) := by
      simp only [t]
      rw [show 2 * ((m : ℝ) * delta / (2 * (1 + delta))) = (m : ℝ) * (delta / (1 + delta)) by
        field_simp]
      have : delta / (1 + delta) < 1 := by rw [div_lt_one (by linarith)]; linarith
      nlinarith
    have hsub : {ω | 1 + delta ≤ ‖applyMat (A ω) q‖ ^ 2} ⊆
        {ω | ENNReal.ofReal (Real.exp (t * (1 + delta))) ≤
             ENNReal.ofReal (Real.exp (t * ‖applyMat (A ω) q‖ ^ 2))} := by
      intro ω hω
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [Set.mem_ofPred.mp hω]))
    have hmeas_exp : Measurable (fun ω => ENNReal.ofReal (Real.exp (t * ‖applyMat (A ω) q‖ ^ 2))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (hmeas_norm.const_mul t))
    have hmarkov := MeasureTheory.mul_meas_ge_le_lintegral₀ (μ := P) hmeas_exp.aemeasurable
      (ENNReal.ofReal (Real.exp (t * (1 + delta))))
    rw [hmgf t ht_lt] at hmarkov
    have h1t : 1 - 2 * t / (m : ℝ) = (1 + delta)⁻¹ := by
      simp only [t]; field_simp; ring
    rw [h1t] at hmarkov
    have hlog_ineq : delta ^ 2 / 4 ≤ delta - Real.log (1 + delta) := by
      let g : ℝ → ℝ := fun x => x - Real.log (1 + x) - x ^ 2 / 4
      have hg0 : g 0 = 0 := by simp [g]
      have hderiv : ∀ x ∈ Set.Icc 0 delta, HasDerivAt g (x * (1 - x) / (2 * (1 + x))) x := by
        intro x hx
        have h1x : 1 + x ≠ 0 := by linarith [hx.1]
        have hd1 : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id x
        have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
          have hc : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + x)⁻¹ * 1) x :=
            (Real.hasDerivAt_log h1x).comp x (hd1.const_add 1)
          simpa [one_div] using hc
        have hd3 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (x / 2) x := by
          have := (hasDerivAt_pow 2 x).div_const 4
          convert this using 1; ring
        have := (hd1.sub hd2).sub hd3
        convert this using 1; field_simp; ring
      have hmono : MonotoneOn g (Set.Icc 0 delta) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 delta) ?_ ?_ ?_
        · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
        · intro x hx; exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxm := interior_subset hx
          rw [(hderiv x hxm).deriv]
          exact div_nonneg (mul_nonneg hxm.1 (by linarith [hxm.2])) (by linarith [hxm.1])
      have := hmono ⟨le_rfl, hd0.le⟩ ⟨hd0.le, le_rfl⟩ hd0.le
      simp only [g, hg0] at this; linarith
    have hrhs_le : Real.exp (-(t * (1 + delta))) *
        ((1 + delta)⁻¹) ^ (-(m : ℝ) / 2) ≤ Real.exp (-(m : ℝ) * delta ^ 2 / 8) := by
      rw [Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith),
        show -(-(m : ℝ) / 2) = (m : ℝ) / 2 by ring,
        Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have htval : t * (1 + delta) = (m : ℝ) * delta / 2 := by simp only [t]; field_simp
      rw [htval]
      nlinarith
    have hle_enn : P {ω | 1 + delta ≤ ‖applyMat (A ω) q‖ ^ 2} ≤
        ENNReal.ofReal (Real.exp (-(m : ℝ) * delta ^ 2 / 8)) := by
      have h1 : ENNReal.ofReal (Real.exp (t * (1 + delta))) *
            P {ω | 1 + delta ≤ ‖applyMat (A ω) q‖ ^ 2} ≤
          ENNReal.ofReal (((1 + delta)⁻¹) ^ (-(m : ℝ) / 2)) :=
        le_trans (by gcongr) hmarkov
      have hinv : (ENNReal.ofReal (Real.exp (t * (1 + delta))))⁻¹ =
          ENNReal.ofReal (Real.exp (-(t * (1 + delta)))) := by
        rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
      have hne0 : ENNReal.ofReal (Real.exp (t * (1 + delta))) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      have hne_top : ENNReal.ofReal (Real.exp (t * (1 + delta))) ≠ ⊤ := ENNReal.ofReal_ne_top
      calc P {ω | 1 + delta ≤ ‖applyMat (A ω) q‖ ^ 2}
          = (ENNReal.ofReal (Real.exp (t * (1 + delta))))⁻¹ *
              (ENNReal.ofReal (Real.exp (t * (1 + delta))) *
                P {ω | 1 + delta ≤ ‖applyMat (A ω) q‖ ^ 2}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hne_top, one_mul]
        _ ≤ ENNReal.ofReal (Real.exp (-(t * (1 + delta)))) *
              ENNReal.ofReal (((1 + delta)⁻¹) ^ (-(m : ℝ) / 2)) := by
            rw [← hinv]; gcongr
        _ = ENNReal.ofReal (Real.exp (-(t * (1 + delta))) *
              ((1 + delta)⁻¹) ^ (-(m : ℝ) / 2)) := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        _ ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) * delta ^ 2 / 8)) :=
            ENNReal.ofReal_le_ofReal hrhs_le
    rw [MeasureTheory.Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans
      (by rw [ENNReal.toReal_ofReal (Real.exp_pos _).le])
  -- Lower tail: t = -m * delta / (2 * (1 - delta))
  have hlo : P.real {ω | ‖applyMat (A ω) q‖ ^ 2 ≤ 1 - delta} ≤
      Real.exp (-(m : ℝ) * delta ^ 2 / 8) := by
    let t := -((m : ℝ) * delta / (2 * (1 - delta)))
    have ht_neg : t < 0 := neg_lt_zero.mpr (div_pos (mul_pos hm_pos hd0) (by linarith))
    have ht_lt : 2 * t < (m : ℝ) := by linarith
    have hsub : {ω | ‖applyMat (A ω) q‖ ^ 2 ≤ 1 - delta} ⊆
        {ω | ENNReal.ofReal (Real.exp (t * (1 - delta))) ≤
             ENNReal.ofReal (Real.exp (t * ‖applyMat (A ω) q‖ ^ 2))} := by
      intro ω hω
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [Set.mem_ofPred.mp hω]))
    have hmeas_exp : Measurable (fun ω => ENNReal.ofReal (Real.exp (t * ‖applyMat (A ω) q‖ ^ 2))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (hmeas_norm.const_mul t))
    have hmarkov := MeasureTheory.mul_meas_ge_le_lintegral₀ (μ := P) hmeas_exp.aemeasurable
      (ENNReal.ofReal (Real.exp (t * (1 - delta))))
    rw [hmgf t ht_lt] at hmarkov
    have h1t : 1 - 2 * t / (m : ℝ) = (1 - delta)⁻¹ := by
      simp only [t]; field_simp; ring
    rw [h1t] at hmarkov
    have hlog_ineq : delta ^ 2 / 2 ≤ -delta - Real.log (1 - delta) := by
      let g : ℝ → ℝ := fun x => -x - Real.log (1 - x) - x ^ 2 / 2
      have hg0 : g 0 = 0 := by simp [g]
      have hderiv : ∀ x ∈ Set.Icc 0 delta, HasDerivAt g (x ^ 2 / (1 - x)) x := by
        intro x hx
        have h1x : 1 - x ≠ 0 := by linarith [hx.2]
        have hd1 : HasDerivAt (fun x : ℝ => -x) (-1) x := (hasDerivAt_id x).neg
        have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - x)) x := by
          have hc : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - x)⁻¹ * (-1)) x :=
            (Real.hasDerivAt_log h1x).comp x ((hasDerivAt_id x).const_sub 1)
          have heq : (1 - x)⁻¹ * (-1) = -1 / (1 - x) := by ring
          rwa [heq] at hc
        have hd3 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
          have := (hasDerivAt_pow 2 x).div_const 2
          convert this using 1; ring
        have := (hd1.sub hd2).sub hd3
        convert this using 1; field_simp; ring
      have hmono : MonotoneOn g (Set.Icc 0 delta) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 delta) ?_ ?_ ?_
        · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
        · intro x hx; exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hxm := interior_subset hx
          rw [(hderiv x hxm).deriv]
          exact div_nonneg (sq_nonneg x) (by linarith [hxm.2])
      have := hmono ⟨le_rfl, hd0.le⟩ ⟨hd0.le, le_rfl⟩ hd0.le
      simp only [g, hg0] at this; linarith
    have hrhs_le : Real.exp (-(t * (1 - delta))) *
        ((1 - delta)⁻¹) ^ (-(m : ℝ) / 2) ≤ Real.exp (-(m : ℝ) * delta ^ 2 / 8) := by
      rw [Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith),
        show -(-(m : ℝ) / 2) = (m : ℝ) / 2 by ring,
        Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have htval : -(t * (1 - delta)) = (m : ℝ) * delta / 2 := by simp only [t]; field_simp
      rw [htval]
      nlinarith
    have hle_enn : P {ω | ‖applyMat (A ω) q‖ ^ 2 ≤ 1 - delta} ≤
        ENNReal.ofReal (Real.exp (-(m : ℝ) * delta ^ 2 / 8)) := by
      have h1 : ENNReal.ofReal (Real.exp (t * (1 - delta))) *
            P {ω | ‖applyMat (A ω) q‖ ^ 2 ≤ 1 - delta} ≤
          ENNReal.ofReal (((1 - delta)⁻¹) ^ (-(m : ℝ) / 2)) :=
        le_trans (by gcongr) hmarkov
      have hinv : (ENNReal.ofReal (Real.exp (t * (1 - delta))))⁻¹ =
          ENNReal.ofReal (Real.exp (-(t * (1 - delta)))) := by
        rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
      have hne0 : ENNReal.ofReal (Real.exp (t * (1 - delta))) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      have hne_top : ENNReal.ofReal (Real.exp (t * (1 - delta))) ≠ ⊤ := ENNReal.ofReal_ne_top
      calc P {ω | ‖applyMat (A ω) q‖ ^ 2 ≤ 1 - delta}
          = (ENNReal.ofReal (Real.exp (t * (1 - delta))))⁻¹ *
              (ENNReal.ofReal (Real.exp (t * (1 - delta))) *
                P {ω | ‖applyMat (A ω) q‖ ^ 2 ≤ 1 - delta}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hne_top, one_mul]
        _ ≤ ENNReal.ofReal (Real.exp (-(t * (1 - delta)))) *
              ENNReal.ofReal (((1 - delta)⁻¹) ^ (-(m : ℝ) / 2)) := by
            rw [← hinv]; gcongr
        _ = ENNReal.ofReal (Real.exp (-(t * (1 - delta))) *
              ((1 - delta)⁻¹) ^ (-(m : ℝ) / 2)) := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        _ ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) * delta ^ 2 / 8)) :=
            ENNReal.ofReal_le_ofReal hrhs_le
    rw [MeasureTheory.Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans
      (by rw [ENNReal.toReal_ofReal (Real.exp_pos _).le])
  have hunion : {ω | delta < |‖applyMat (A ω) q‖ ^ 2 - 1|} ⊆
      {ω | 1 + delta ≤ ‖applyMat (A ω) q‖ ^ 2} ∪
      {ω | ‖applyMat (A ω) q‖ ^ 2 ≤ 1 - delta} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases lt_abs.mp hω with h | h <;> [left; right] <;> linarith
  calc P.real {ω | delta < |‖applyMat (A ω) q‖ ^ 2 - 1|}
      ≤ P.real ({ω | 1 + delta ≤ ‖applyMat (A ω) q‖ ^ 2} ∪
          {ω | ‖applyMat (A ω) q‖ ^ 2 ≤ 1 - delta}) :=
        MeasureTheory.measureReal_mono hunion
    _ ≤ P.real {ω | 1 + delta ≤ ‖applyMat (A ω) q‖ ^ 2} +
          P.real {ω | ‖applyMat (A ω) q‖ ^ 2 ≤ 1 - delta} :=
        MeasureTheory.measureReal_union_le _ _
    _ ≤ Real.exp (-(m : ℝ) * delta ^ 2 / 8) + Real.exp (-(m : ℝ) * delta ^ 2 / 8) :=
        add_le_add hup hlo
    _ = 2 * Real.exp (-(m : ℝ) * delta ^ 2 / 8) := by ring

private lemma exists_quarter_net_sphere {n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ Q : Finset (EuclideanSpace ℝ (Fin n)),
      Q.card ≤ 9 ^ Module.finrank ℝ V ∧
      (∀ q ∈ Q, q ∈ V ∧ ‖q‖ = 1) ∧
      (∀ v ∈ V, ‖v‖ = 1 → ∃ q ∈ Q, ‖v - q‖ ≤ 1 / 4) := by
  classical
  let k := Module.finrank ℝ V
  by_cases hk : k = 0
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro v hv hvn
    have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp hk
    rw [hVbot, Submodule.mem_bot] at hv
    simp [hv] at hvn
  have hkp : 0 < k := Nat.pos_of_ne_zero hk
  let b : OrthonormalBasis (Fin k) ℝ V := stdOrthonormalBasis ℝ V
  let S : Set (EuclideanSpace ℝ (Fin k)) := Metric.sphere 0 1
  -- Volumetric packing bound: any (1/4)-separated finset in S has card <= 9^k
  have hpack_bound : ∀ Q : Finset (EuclideanSpace ℝ (Fin k)),
      (∀ q ∈ Q, ‖q‖ = 1) →
      (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → (1 / 4 : ℝ) ≤ ‖p - q‖) →
      Q.card ≤ 9 ^ k := by
    intro Q hQunit hQsep
    have hdisj : Set.PairwiseDisjoint (Q : Set (EuclideanSpace ℝ (Fin k)))
        (fun q => Metric.ball q (1 / 8)) := by
      intro p hp q hq hpq
      refine Set.disjoint_left.mpr fun x hxp hxq => ?_
      simp only [Metric.mem_ball, dist_eq_norm] at hxp hxq
      have htri : ‖p - q‖ ≤ ‖p - x‖ + ‖x - q‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (p - x) (x - q)
      rw [norm_sub_rev p x] at htri
      linarith [hQsep p hp q hq hpq]
    have hsub : (⋃ q ∈ (Q : Set (EuclideanSpace ℝ (Fin k))), Metric.ball q (1 / 8)) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (9 / 8) := by
      intro x hx
      simp only [Set.mem_iUnion, Finset.mem_coe, Metric.mem_ball, dist_eq_norm, sub_zero] at hx ⊢
      rcases hx with ⟨q, hq, hxq⟩
      have : ‖x‖ ≤ ‖x - q‖ + ‖q‖ := by simpa using norm_add_le (x - q) q
      linarith [hQunit q hq]
    have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
      have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
        simpa [finrank_euclideanSpace_fin] using hkp
      exact Module.nontrivial_of_finrank_pos hpos
    have hvol_le : ∑ q ∈ Q, MeasureTheory.volume (Metric.ball q (1 / 8)) ≤
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (9 / 8)) := by
      rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
      exact MeasureTheory.measure_mono hsub
    have hball : ∀ (q : EuclideanSpace ℝ (Fin k)) {r : ℝ}, 0 < r →
        MeasureTheory.volume (Metric.ball q r) =
          ENNReal.ofReal (r ^ k) * MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) := by
      intro q r hr
      simpa [finrank_euclideanSpace_fin] using
        MeasureTheory.Measure.addHaar_ball_of_pos MeasureTheory.volume q hr
    simp_rw [hball _ (show (0 : ℝ) < 1 / 8 by norm_num),
      hball _ (show (0 : ℝ) < 9 / 8 by norm_num)] at hvol_le
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hvol_le
    have hunit_pos : 0 < MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) :=
      Metric.measure_ball_pos MeasureTheory.volume 0 one_pos
    have hunit_fin : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) ≠ ⊤ :=
      (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume)
        (x := (0 : EuclideanSpace ℝ (Fin k))) (r := 1)).ne
    have hle1 : (Q.card : ENNReal) * ENNReal.ofReal ((1 / 8 : ℝ) ^ k) ≤
        ENNReal.ofReal ((9 / 8 : ℝ) ^ k) := by
      have hc := ENNReal.mul_inv_cancel hunit_pos.ne' hunit_fin
      calc (Q.card : ENNReal) * ENNReal.ofReal ((1 / 8 : ℝ) ^ k)
          = (Q.card : ENNReal) * ENNReal.ofReal ((1 / 8 : ℝ) ^ k) *
              (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) *
              (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1))⁻¹) := by
            rw [hc, mul_one]
        _ = ((Q.card : ENNReal) * ENNReal.ofReal ((1 / 8 : ℝ) ^ k) *
              MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)) *
              (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1))⁻¹ := by
            simp only [mul_assoc]
        _ ≤ (ENNReal.ofReal ((9 / 8 : ℝ) ^ k) *
              MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)) *
              (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1))⁻¹ := by
            gcongr
        _ = ENNReal.ofReal ((9 / 8 : ℝ) ^ k) := by
            rw [mul_assoc, hc, mul_one]
    have hreal : (Q.card : ℝ) * (1 / 8 : ℝ) ^ k ≤ (9 / 8 : ℝ) ^ k := by
      have h1 : ENNReal.ofReal ((Q.card : ℝ) * (1 / 8 : ℝ) ^ k) ≤
          ENNReal.ofReal ((9 / 8 : ℝ) ^ k) := by
        simpa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using hle1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hcalc : (Q.card : ℝ) ≤ (9 : ℝ) ^ k := by
      have hpos : (0 : ℝ) < (1 / 8 : ℝ) ^ k := by positivity
      have heq : (9 / 8 : ℝ) ^ k = (9 : ℝ) ^ k * (1 / 8 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      nlinarith
    exact_mod_cast hcalc
  -- Existence of a maximal (1/4)-separated finset on S via strong induction on card
  have hex_max : ∃ Q : Finset (EuclideanSpace ℝ (Fin k)),
      (∀ q ∈ Q, ‖q‖ = 1) ∧
      (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → (1 / 4 : ℝ) ≤ ‖p - q‖) ∧
      (∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 1 → ∃ q ∈ Q, ‖x - q‖ < 1 / 4) := by
    let valid : Finset (EuclideanSpace ℝ (Fin k)) → Prop := fun Q =>
      (∀ q ∈ Q, ‖q‖ = 1) ∧ (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → (1 / 4 : ℝ) ≤ ‖p - q‖)
    let cards : Set ℕ := {r | ∃ Q, valid Q ∧ Q.card = r}
    have hne : cards.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    have hbdd : BddAbove cards := ⟨9 ^ k, by rintro r ⟨Q, ⟨h1, h2⟩, rfl⟩; exact hpack_bound Q h1 h2⟩
    let rmax := sSup cards
    have hmem : rmax ∈ cards := Nat.sSup_mem hne hbdd
    rcases hmem with ⟨Q, ⟨hQ1, hQ2⟩, hQcard⟩
    refine ⟨Q, hQ1, hQ2, ?_⟩
    intro x hx
    by_contra hfar
    push Not at hfar
    have hx_not : x ∉ Q := fun hmemQ => by
      have := hfar x hmemQ; simp at this; linarith
    have hvalid' : valid (insert x Q) := by
      refine ⟨fun q hq => ?_, fun p hp q hq hpq => ?_⟩
      · rcases Finset.mem_insert.mp hq with rfl | hqQ
        · exact hx
        · exact hQ1 q hqQ
      · rcases Finset.mem_insert.mp hp with rfl | hpQ <;>
          rcases Finset.mem_insert.mp hq with rfl | hqQ
        · exact (hpq rfl).elim
        · exact hfar q hqQ
        · rw [norm_sub_rev]; exact hfar p hpQ
        · exact hQ2 p hpQ q hqQ hpq
    have hle_max : (insert x Q).card ≤ rmax := le_csSup hbdd ⟨insert x Q, hvalid', rfl⟩
    rw [Finset.card_insert_of_notMem hx_not, hQcard] at hle_max
    omega
  rcases hex_max with ⟨Qk, hQk1, hQk2, hQk_cov⟩
  let emb : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) := fun x => (b.repr.symm x).1
  refine ⟨Qk.image emb, ?_, ?_, ?_⟩
  · exact le_trans (Finset.card_image_le) (hpack_bound Qk hQk1 hQk2)
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    refine ⟨(b.repr.symm x).2, ?_⟩
    change ‖b.repr.symm x‖ = 1
    rw [b.repr.symm.norm_map, hQk1 x hx]
  · intro v hv hvn
    let x := b.repr ⟨v, hv⟩
    have hx_norm : ‖x‖ = 1 := by
      show ‖b.repr ⟨v, hv⟩‖ = 1
      rw [b.repr.norm_map]; exact hvn
    rcases hQk_cov x hx_norm with ⟨y, hy, hxy⟩
    refine ⟨emb y, Finset.mem_image_of_mem emb hy, ?_⟩
    have heq : ‖v - emb y‖ = ‖b.repr.symm (x - y)‖ := by
      have : b.repr.symm x = ⟨v, hv⟩ := b.repr.symm_apply_apply ⟨v, hv⟩
      rw [map_sub, this]; rfl
    rw [heq, b.repr.symm.norm_map]
    exact hxy.le

private lemma net_to_subspace_drip {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {Q : Finset (EuclideanSpace ℝ (Fin n))}
    {delta' : ℝ} (_hd' : 0 ≤ delta')
    (hQ_in : ∀ q ∈ Q, q ∈ V ∧ ‖q‖ = 1)
    (hQ_cov : ∀ v ∈ V, ‖v‖ = 1 → ∃ q ∈ Q, ‖v - q‖ ≤ 1 / 4)
    (hQ_rip : ∀ q ∈ Q, |‖applyMat A q‖ ^ 2 - 1| ≤ delta') :
    ∀ v ∈ V, (1 - 2 * delta') * ‖v‖ ^ 2 ≤ ‖applyMat A v‖ ^ 2 ∧
      ‖applyMat A v‖ ^ 2 ≤ (1 + 2 * delta') * ‖v‖ ^ 2 := by
  let B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun u w => inner ℝ (applyMat A u) (applyMat A w) - inner ℝ u w
  have hB_diag : ∀ v, B v v = ‖applyMat A v‖ ^ 2 - ‖v‖ ^ 2 := fun v => by
    simp [B]
  have hB_sym : ∀ u w, B u w = B w u := fun u w => by
    simp [B, real_inner_comm]
  have hB_sub_diag : ∀ v q, B v v - B q q = B (v - q) (v + q) := fun v q => by
    have hs1 : inner ℝ (applyMat A q) (applyMat A v) = inner ℝ (applyMat A v) (applyMat A q) :=
      real_inner_comm _ _
    have hs2 : inner ℝ q v = inner ℝ v q := real_inner_comm _ _
    simp only [B, applyMat_sub, applyMat_add, inner_sub_left, inner_add_right, hs1, hs2]; ring
  let S : Set (EuclideanSpace ℝ (Fin n)) := (V : Set _) ∩ Metric.sphere 0 1
  by_cases hSne : S.Nonempty
  · have hcompact : IsCompact S :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).inter_left V.isClosed_of_finiteDimensional
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin n) => |B v v|) := by
      have hA_cont : Continuous (applyMat A) := by
        have hrow_cont : ∀ (i : Fin m) (S : Finset (Fin n)),
            Continuous (fun v : EuclideanSpace ℝ (Fin n) => ∑ j ∈ S, A i j * v j) := by
          intro i S'
          classical
          induction S' using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a S' ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (continuous_const.mul
              ((continuous_apply a).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous)).add ih
        have hcomp : Continuous (fun v : EuclideanSpace ℝ (Fin n) => (A.mulVec v.ofLp)) :=
          continuous_pi fun i => hrow_cont i Finset.univ
        exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp hcomp
      refine continuous_abs.comp ?_
      simp_rw [hB_diag]
      exact (hA_cont.norm.pow 2).sub (continuous_norm.pow 2)
    rcases hcompact.exists_isMaxOn hSne hcont.continuousOn with ⟨v0, hv0S, hv0max⟩
    let M := |B v0 v0|
    have hM_nn : 0 ≤ M := abs_nonneg _
    have hM_bound : ∀ v ∈ V, |B v v| ≤ M * ‖v‖ ^ 2 := by
      intro v hv
      by_cases h0 : v = 0
      · subst h0; simp [hB_diag, applyMat_zero]
      · have hnp : 0 < ‖v‖ := norm_pos_iff.mpr h0
        have huS : (‖v‖⁻¹ • v) ∈ S := by
          refine ⟨V.smul_mem _ hv, ?_⟩
          simp [norm_smul, hnp.ne']
        have hle : |B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v)| ≤ M := hv0max huS
        have hsc : B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * B v v := by
          simp only [B, applyMat_smul, real_inner_smul_left, real_inner_smul_right]; ring
        rw [hsc, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hnp))] at hle
        calc |B v v| = ‖v‖ ^ 2 * ((‖v‖ ^ 2)⁻¹ * |B v v|) := by field_simp
          _ ≤ ‖v‖ ^ 2 * M := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
          _ = M * ‖v‖ ^ 2 := mul_comm _ _
    have hB_bilin : ∀ u ∈ V, ∀ w ∈ V, |B u w| ≤ M * ‖u‖ * ‖w‖ := by
      intro u hu w hw
      by_cases hu0 : u = 0
      · subst hu0; simp [B, applyMat_zero]
      by_cases hw0 : w = 0
      · subst hw0; simp [B, applyMat_zero]
      have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u' := ‖u‖⁻¹ • u
      let w' := ‖w‖⁻¹ • w
      have hu' : ‖u'‖ = 1 := by simp [u', norm_smul, hup.ne']
      have hw' : ‖w'‖ = 1 := by simp [w', norm_smul, hwp.ne']
      have hpol : 4 * B u' w' = B (u' + w') (u' + w') - B (u' - w') (u' - w') := by
        simp only [hB_diag, applyMat_add, applyMat_sub, norm_add_sq_real, norm_sub_sq_real, B]
        ring
      have h1 := hM_bound (u' + w') (V.add_mem (V.smul_mem _ hu) (V.smul_mem _ hw))
      have h2 := hM_bound (u' - w') (V.sub_mem (V.smul_mem _ hu) (V.smul_mem _ hw))
      have hpar : ‖u' + w'‖ ^ 2 + ‖u' - w'‖ ^ 2 = 4 := by
        rw [norm_add_sq_real, norm_sub_sq_real, hu', hw']; ring
      have hunit : |B u' w'| ≤ M := by
        rw [abs_le] at h1 h2 ⊢
        constructor <;> nlinarith
      have hsc : B u' w' = (‖u‖ * ‖w‖)⁻¹ * B u w := by
        simp only [B, u', w', applyMat_smul, real_inner_smul_left, real_inner_smul_right]; ring
      rw [hsc, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hup hwp))] at hunit
      calc |B u w| = (‖u‖ * ‖w‖) * ((‖u‖ * ‖w‖)⁻¹ * |B u w|) := by field_simp
        _ ≤ (‖u‖ * ‖w‖) * M := mul_le_mul_of_nonneg_left hunit (mul_pos hup hwp).le
        _ = M * ‖u‖ * ‖w‖ := by ring
    rcases hQ_cov v0 hv0S.1 (by simpa [Metric.mem_sphere] using hv0S.2) with ⟨q, hq, hdist⟩
    have hq_info := hQ_in q hq
    have hv0_norm : ‖v0‖ = 1 := by simpa [Metric.mem_sphere] using hv0S.2
    have hdiff : |B v0 v0 - B q q| ≤ M / 2 := by
      rw [hB_sub_diag]
      have h1 := hB_bilin (v0 - q) (V.sub_mem hv0S.1 hq_info.1)
        (v0 + q) (V.add_mem hv0S.1 hq_info.1)
      have hsum_n : ‖v0 + q‖ ≤ 2 := by linarith [norm_add_le v0 q]
      calc |B (v0 - q) (v0 + q)| ≤ M * ‖v0 - q‖ * ‖v0 + q‖ := h1
        _ ≤ M * (1 / 4) * 2 := by
            have := mul_le_mul hdist hsum_n (norm_nonneg _) (by norm_num)
            nlinarith
        _ = M / 2 := by ring
    have hq_bd : |B q q| ≤ delta' := by
      rw [hB_diag, hq_info.2, one_pow]; exact hQ_rip q hq
    have hM_le : M ≤ 2 * delta' := by
      have htri : |B v0 v0| ≤ |B v0 v0 - B q q| + |B q q| := by
        simpa [sub_add_cancel] using abs_add_le (B v0 v0 - B q q) (B q q)
      linarith
    intro v hv
    have hb := hM_bound v hv
    rw [hB_diag, abs_le] at hb
    constructor <;> nlinarith [sq_nonneg ‖v‖]
  · intro v hv
    by_cases h0 : v = 0
    · subst h0; simp [applyMat_zero]
    · exfalso
      apply hSne
      refine ⟨‖v‖⁻¹ • v, V.smul_mem _ hv, ?_⟩
      simp [norm_smul, (norm_pos_iff.mpr h0).ne']

private lemma choose_le_exp_bound (d r : ℕ) (hr : 0 < r) (hrd : r ≤ d) :
    (d.choose r : ℝ) ≤ (Real.exp 1 * (d : ℝ) / (r : ℝ)) ^ r := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hr hrd)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hx_pos : (0 : ℝ) < (r : ℝ) / (d : ℝ) := div_pos hr_pos hd_pos
  have hterm : ((r : ℝ) / (d : ℝ)) ^ r * (d.choose r : ℝ) ≤ (1 + (r : ℝ) / (d : ℝ)) ^ d := by
    rw [add_comm, add_pow]
    have hmem : r ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    calc ((r : ℝ) / (d : ℝ)) ^ r * (d.choose r : ℝ)
        = ((r : ℝ) / (d : ℝ)) ^ r * 1 ^ (d - r) * (d.choose r : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range (d + 1),
            ((r : ℝ) / (d : ℝ)) ^ k * 1 ^ (d - k) * (d.choose k : ℝ) := by
          exact Finset.single_le_sum
            (f := fun k => ((r : ℝ) / (d : ℝ)) ^ k * 1 ^ (d - k) * (d.choose k : ℝ))
            (fun k _ => by positivity) hmem
  have hexp : (1 + (r : ℝ) / (d : ℝ)) ^ d ≤ Real.exp (r : ℝ) := by
    have h1 : 1 + (r : ℝ) / (d : ℝ) ≤ Real.exp ((r : ℝ) / (d : ℝ)) := by
      linarith [Real.add_one_le_exp ((r : ℝ) / (d : ℝ))]
    calc (1 + (r : ℝ) / (d : ℝ)) ^ d
        ≤ (Real.exp ((r : ℝ) / (d : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) h1 d
      _ = Real.exp ((d : ℝ) * ((r : ℝ) / (d : ℝ))) := (Real.exp_nat_mul _ d).symm
      _ = Real.exp (r : ℝ) := by field_simp
  have hpow : (Real.exp 1 * (d : ℝ) / (r : ℝ)) ^ r =
      Real.exp (r : ℝ) * (((r : ℝ) / (d : ℝ)) ^ r)⁻¹ := by
    rw [show Real.exp 1 * (d : ℝ) / (r : ℝ) = Real.exp 1 * ((r : ℝ) / (d : ℝ))⁻¹ by field_simp,
      mul_pow, ← Real.exp_nat_mul, mul_one, inv_pow]
  rw [hpow]
  calc (d.choose r : ℝ)
      = (((r : ℝ) / (d : ℝ)) ^ r * (d.choose r : ℝ)) * (((r : ℝ) / (d : ℝ)) ^ r)⁻¹ := by
        field_simp
    _ ≤ Real.exp (r : ℝ) * (((r : ℝ) / (d : ℝ)) ^ r)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_trans hterm hexp) (by positivity)

theorem prove_claim_1 : claim_1 := by
  refine ⟨16, 10, 2, 8192, 1 / 1024,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro Ω _ P _ n d m s hs hsd hm_bound D A hD hA
  have hlog_ge_one : 1 ≤ Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hge_e : Real.exp 1 ≤ Real.exp 1 * (d : ℝ) / (s : ℝ) := by
      rw [le_div_iff₀ hs_pos]
      have : (s : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsd
      nlinarith [Real.exp_pos 1]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) :=
          Real.log_le_log (Real.exp_pos 1) hge_e
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    nlinarith
  have hm : 0 < m := by exact_mod_cast hm_pos_real
  let r := min (2 * s) d
  have hr_pos : 0 < r := lt_min (by omega) (lt_of_lt_of_le hs hsd)
  have hr_le_d : r ≤ d := Nat.min_le_right _ _
  have hr_le_2s : r ≤ 2 * s := Nat.min_le_left _ _
  let subs : Finset (Finset (Fin d)) := Finset.univ.powersetCard r
  let colSub : Finset (Fin d) → Submodule ℝ (EuclideanSpace ℝ (Fin n)) := fun T =>
    Submodule.span ℝ ((fun j : Fin d => WithLp.toLp 2 (fun i : Fin n => D i j)) '' (T : Set (Fin d)))
  have hnet_ex : ∀ T : Finset (Fin d), ∃ Q : Finset (EuclideanSpace ℝ (Fin n)),
      Q.card ≤ 9 ^ Module.finrank ℝ (colSub T) ∧
      (∀ q ∈ Q, q ∈ colSub T ∧ ‖q‖ = 1) ∧
      (∀ v ∈ colSub T, ‖v‖ = 1 → ∃ q ∈ Q, ‖v - q‖ ≤ 1 / 4) :=
    fun T => exists_quarter_net_sphere (colSub T)
  choose Q hQ_card hQ_in hQ_cov using hnet_ex
  let bad : Set Ω := ⋃ T ∈ subs, ⋃ q ∈ Q T, {ω | (1 / 8 : ℝ) < |‖applyMat (A ω) q‖ ^ 2 - 1|}
  let E : Set Ω := badᶜ
  have hmeas_q : ∀ q : EuclideanSpace ℝ (Fin n),
      MeasurableSet {ω | (1 / 8 : ℝ) < |‖applyMat (A ω) q‖ ^ 2 - 1|} := by
    intro q
    have hmn : Measurable (fun ω => ‖applyMat (A ω) q‖ ^ 2) := by
      have : (fun ω => ‖applyMat (A ω) q‖ ^ 2) =
          (fun ω => ∑ i : Fin m, (∑ j : Fin n, A ω i j * q j) ^ 2) := by
        ext ω; rw [norm_sq_eq_sum_sq]; simp_rw [applyMat_apply]
      rw [this]
      exact Finset.measurable_sum _ fun i _ =>
        (Finset.measurable_sum _ fun j _ => (hA.1 i j).mul_const _).pow_const 2
    exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (hmn.sub_const 1))
  have hbad_meas : MeasurableSet bad :=
    Finset.measurableSet_biUnion subs fun T _ =>
      Finset.measurableSet_biUnion (Q T) fun q _ => hmeas_q q
  have hfinrank_le : ∀ T : Finset (Fin d), Module.finrank ℝ (colSub T) ≤ T.card := by
    intro T
    calc Module.finrank ℝ (colSub T)
        ≤ ((fun j : Fin d => WithLp.toLp 2 (fun i : Fin n => D i j)) '' (T : Set (Fin d))).toFinset.card :=
          finrank_span_le_card _
      _ = (T.image (fun j : Fin d => WithLp.toLp 2 (fun i : Fin n => D i j))).card := by
          congr 1; ext; simp
      _ ≤ T.card := Finset.card_image_le
  have hbad_prob : P.real bad ≤ 2 * Real.exp (-(1 / 1024 : ℝ) * (m : ℝ)) := by
    have hsub_union : P.real bad ≤
        ∑ T ∈ subs, ∑ q ∈ Q T, P.real {ω | (1 / 8 : ℝ) < |‖applyMat (A ω) q‖ ^ 2 - 1|} := by
      refine le_trans (MeasureTheory.measureReal_biUnion_finset_le subs _) ?_
      refine Finset.sum_le_sum fun T _ => ?_
      exact MeasureTheory.measureReal_biUnion_finset_le (Q T) _
    have hq_tail : ∀ T ∈ subs, ∀ q ∈ Q T,
        P.real {ω | (1 / 8 : ℝ) < |‖applyMat (A ω) q‖ ^ 2 - 1|} ≤
          2 * Real.exp (-(m : ℝ) / 512) := by
      intro T _ q hq
      have := gaussian_jl_tail hm hA (hQ_in T q hq).2 (delta := 1 / 8)
        (by norm_num) (by norm_num)
      convert this using 2; ring
    have hQ_card_le : ∀ T ∈ subs, (Q T).card ≤ 9 ^ (2 * s) := by
      intro T hT
      have hTc : T.card = r := (Finset.mem_powersetCard.mp hT).2
      calc (Q T).card ≤ 9 ^ Module.finrank ℝ (colSub T) := hQ_card T
        _ ≤ 9 ^ T.card := Nat.pow_le_pow_right (by norm_num) (hfinrank_le T)
        _ ≤ 9 ^ (2 * s) := Nat.pow_le_pow_right (by norm_num) (hTc ▸ hr_le_2s)
    have hsubs_card : (subs.card : ℝ) * (9 ^ (2 * s) : ℝ) ≤
        Real.exp (8 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) := by
      have hsc : subs.card = d.choose r := by simp [subs, Finset.card_powersetCard]
      have hchoose : (d.choose r : ℝ) ≤ (Real.exp 1 * (d : ℝ) / (s : ℝ)) ^ (2 * s) := by
        by_cases hcase : 2 * s ≤ d
        · have hreq : r = 2 * s := Nat.min_eq_left hcase
          rw [hreq]
          calc (d.choose (2 * s) : ℝ)
              ≤ (Real.exp 1 * (d : ℝ) / ((2 * s : ℕ) : ℝ)) ^ (2 * s) :=
                choose_le_exp_bound d (2 * s) (by omega) hcase
            _ ≤ (Real.exp 1 * (d : ℝ) / (s : ℝ)) ^ (2 * s) := by
                gcongr
                push_cast; linarith
        · have hreq : r = d := Nat.min_eq_right (by omega)
          rw [hreq, Nat.choose_self]
          have hge1 : 1 ≤ Real.exp 1 * (d : ℝ) / (s : ℝ) := by
            have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            rw [le_div_iff₀ (Nat.cast_pos.mpr hs)]
            have : (s : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsd
            nlinarith
          exact one_le_pow₀ hge1
      have h9_le : (9 : ℝ) ≤ Real.exp 3 := by
        have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by
          have := Real.exp_one_gt_d9; linarith
        have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith [sq_nonneg (Real.exp 1)]
      rw [hsc]
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hs hsd)
      have hratio_pos : 0 < Real.exp 1 * (d : ℝ) / (s : ℝ) := by positivity
      calc (d.choose r : ℝ) * (9 : ℝ) ^ (2 * s)
          ≤ (Real.exp 1 * (d : ℝ) / (s : ℝ)) ^ (2 * s) * (Real.exp 3) ^ (2 * s) := by
            gcongr
        _ = Real.exp ((2 * s : ℕ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) *
              Real.exp ((2 * s : ℕ) * 3) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hratio_pos, mul_comm (Real.log _),
              ← Real.exp_nat_mul]
        _ = Real.exp ((2 * (s : ℝ)) * (Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) + 3)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (8 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) := by
            refine Real.exp_le_exp.mpr ?_
            nlinarith
    calc P.real bad
        ≤ ∑ T ∈ subs, ∑ _q ∈ Q T, (2 * Real.exp (-(m : ℝ) / 512)) :=
          le_trans hsub_union (Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun q hq =>
            hq_tail T hT q hq)
      _ = ∑ T ∈ subs, ((Q T).card : ℝ) * (2 * Real.exp (-(m : ℝ) / 512)) := by
          refine Finset.sum_congr rfl fun T _ => by simp
      _ ≤ ∑ _T ∈ subs, (9 ^ (2 * s) : ℝ) * (2 * Real.exp (-(m : ℝ) / 512)) := by
          refine Finset.sum_le_sum fun T hT => ?_
          have hcard : ((Q T).card : ℝ) ≤ (9 ^ (2 * s) : ℝ) := by exact_mod_cast hQ_card_le T hT
          gcongr
      _ = ((subs.card : ℝ) * (9 ^ (2 * s) : ℝ)) * (2 * Real.exp (-(m : ℝ) / 512)) := by
          simp; ring
      _ ≤ Real.exp (8 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ))) *
            (2 * Real.exp (-(m : ℝ) / 512)) := by
          gcongr
      _ = 2 * Real.exp (8 * (s : ℝ) * Real.log (Real.exp 1 * (d : ℝ) / (s : ℝ)) - (m : ℝ) / 512) := by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf
      _ ≤ 2 * Real.exp (-(1 / 1024 : ℝ) * (m : ℝ)) := by
          gcongr; linarith
  refine ⟨E, hbad_meas.compl, ?_, ?_⟩
  · have hcompl : P.real E = 1 - P.real bad := by
      simp [E, MeasureTheory.measureReal_compl hbad_meas]
    rw [hcompl]; linarith
  · intro ω hω f z eps f_hat fs heps hz hp1 hfs
    have hDRIP : hasDRIP (A ω) D (2 * s) (1 / 4) := by
      intro v hv
      rcases hv with ⟨x, hsp, rfl⟩
      let Sx : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => x j ≠ 0)
      have hSx_le : Sx.card ≤ r := le_min hsp (by
        calc Sx.card ≤ (Finset.univ : Finset (Fin d)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = d := by simp)
      have hrem : r - Sx.card ≤ Sxᶜ.card := by
        have := Finset.card_compl Sx
        simp only [Fintype.card_fin] at this
        omega
      rcases Finset.exists_subset_card_eq hrem with ⟨R, hRsub, hRcard⟩
      let T : Finset (Fin d) := Sx ∪ R
      have hdisj : Disjoint Sx R := Finset.disjoint_left.mpr fun k hk1 hk2 =>
        (Finset.mem_compl.mp (hRsub hk2)) hk1
      have hT_mem : T ∈ subs := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_union_of_disjoint hdisj, hRcard]; omega
      have hv_in : applyMat D x ∈ colSub T := by
        have heq : applyMat D x = ∑ j ∈ Sx, (x j) • WithLp.toLp 2 (fun i : Fin n => D i j) := by
          ext i
          rw [applyMat_apply]
          have hrhs : (∑ j ∈ Sx, (x j) • WithLp.toLp 2 (fun i : Fin n => D i j)).ofLp i =
              ∑ j ∈ Sx, x j * D i j := by
            rw [WithLp.ofLp_sum, Finset.sum_apply]
            rfl
          rw [hrhs]
          rw [← Finset.sum_subset (Finset.subset_univ Sx)]
          · refine Finset.sum_congr rfl fun j _ => by ring
          · intro j _ hj
            simp only [Sx, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
            simp [hj]
        rw [heq]
        refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨j, Finset.mem_union_left R hj, rfl⟩
      have hQ_rip : ∀ q ∈ Q T, |‖applyMat (A ω) q‖ ^ 2 - 1| ≤ 1 / 8 := by
        intro q hq
        by_contra hgt
        push Not at hgt
        apply hω
        exact Set.mem_biUnion hT_mem (Set.mem_biUnion hq hgt)
      have hres := net_to_subspace_drip (show (0 : ℝ) ≤ 1 / 8 by norm_num)
        (hQ_in T) (hQ_cov T) hQ_rip (applyMat D x) hv_in
      convert hres using 2 <;> norm_num
    have hlt : (1 / 4 : ℝ) < Real.sqrt 2 - 1 := by
      have : (5 / 4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hrec := main_recovery_of_drip hs (by norm_num) hlt hD hDRIP heps hz hp1 hfs
    have hsq2_lb : (141 / 100 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsq2_ub : Real.sqrt 2 < (142 / 100 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq54_ub : Real.sqrt (1 + 1 / 4 : ℝ) < (112 / 100 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hden_pos : 0 < 1 - (1 + Real.sqrt 2) * (1 / 4) := by linarith
    have hC0_le : 4 * Real.sqrt (1 + 1 / 4 : ℝ) / (1 - (1 + Real.sqrt 2) * (1 / 4)) ≤ 16 := by
      rw [div_le_iff₀ hden_pos]; linarith
    have hC1_le : 2 * (1 + (Real.sqrt 2 - 1) * (1 / 4)) / (1 - (1 + Real.sqrt 2) * (1 / 4)) ≤ 10 := by
      rw [div_le_iff₀ hden_pos]; linarith
    have htail_nn : 0 ≤ l1Norm (applyMat D.transpose f - fs) / Real.sqrt s :=
      div_nonneg (l1Norm_nonneg _) (Real.sqrt_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right hC0_le heps
    have h2 := mul_le_mul_of_nonneg_right hC1_le htail_nn
    have hsum := add_le_add h1 h2
    rw [mul_div_assoc]
    exact le_trans hrec hsum

end Audit.A8198
