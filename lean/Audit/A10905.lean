import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10905

noncomputable def signSample {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → Bool) (i : Fin d) : ℝ :=
  ∑ j, A i j * (if s j then (1 : ℝ) else -1)

noncomputable def pairingTensor {d : ℕ} (i j k l : Fin d) : ℝ :=
  (if i = j ∧ k = l then 1 else 0) + (if i = k ∧ j = l then 1 else 0) +
    (if i = l ∧ j = k then 1 else 0)

def claim_1 : Prop :=
  ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ), A * A.transpose = 1 →
    ∀ i j k l : Fin d,
      (∑ s : Fin d → Bool, (pairingTensor i j k l -
        signSample A s i * signSample A s j * signSample A s k * signSample A s l) / 2) /
        (2 : ℝ) ^ d = ∑ r, A i r * A j r * A k r * A l r

abbrev OptVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

def eqFeas {d m : ℕ} (c : Fin m → OptVec d → ℝ) (x : OptVec d) : Prop :=
  ∀ i, c i x = 0

def eqMin {d m : ℕ} (f : OptVec d → ℝ) (c : Fin m → OptVec d → ℝ) (x : OptVec d) : Prop :=
  eqFeas c x ∧ ∃ r : ℝ, 0 < r ∧ ∀ y, eqFeas c y → ‖y - x‖ < r → f x ≤ f y

noncomputable def eqLagr {d m : ℕ} (f : OptVec d → ℝ) (c : Fin m → OptVec d → ℝ)
    (a : Fin m → ℝ) (y : OptVec d) : ℝ := f y - ∑ i, a i * c i y

noncomputable def eqNormal {d m : ℕ} (c : Fin m → OptVec d → ℝ) (x : OptVec d) : Submodule ℝ (OptVec d) :=
  Submodule.span ℝ (Set.range fun i => gradient (c i) x)

def claim_2 : Prop :=
  ∀ (d m : ℕ) (f : OptVec d → ℝ) (c : Fin m → OptVec d → ℝ) (x : OptVec d),
    eqMin f c x → ContDiff ℝ 1 f → (∀ i, ContDiff ℝ 1 (c i)) →
    LinearIndependent ℝ (fun i => gradient (c i) x) →
    ∃ a : Fin m → ℝ, gradient (eqLagr f c a) x = 0 ∧ ∀ i, c i x = 0

-- [REPAIR] Second derivatives at x require first derivatives nearby. No continuity of those derivatives away from x is imposed.
def claim_3 : Prop :=
  ∀ (d m : ℕ) (c : Fin m → OptVec d → ℝ) (f : OptVec d → ℝ) (x : OptVec d),
    eqMin f c x → LinearIndependent ℝ (fun i => gradient (c i) x) →
    (∃ r : ℝ, 0 < r ∧ ∀ y, ‖y - x‖ < r → DifferentiableAt ℝ f y ∧ ∀ i, DifferentiableAt ℝ (c i) y) →
    DifferentiableAt ℝ (fderiv ℝ f) x → (∀ i, DifferentiableAt ℝ (fderiv ℝ (c i)) x) →
    ∀ a : Fin m → ℝ, gradient (eqLagr f c a) x = 0 →
    ∀ v : OptVec d, (∀ i, fderiv ℝ (c i) x v = 0) →
      0 ≤ fderiv ℝ (fderiv ℝ (eqLagr f c a)) x v v

-- [REPAIR] Regularity: require first derivatives near x and second derivatives at x as implicit
-- in the second-order test. No constraint independence is assumed here.
def claim_4 : Prop :=
  ∀ (d m : ℕ) (f : OptVec d → ℝ) (c : Fin m → OptVec d → ℝ) (x : OptVec d),
    (∃ r : ℝ, 0 < r ∧ ∀ z, ‖z - x‖ < r → DifferentiableAt ℝ f z ∧ ∀ i, DifferentiableAt ℝ (c i) z) →
    DifferentiableAt ℝ (fderiv ℝ f) x →
    (∀ i, DifferentiableAt ℝ (c i) x ∧ DifferentiableAt ℝ (fderiv ℝ (c i)) x) →
    eqFeas c x → ∀ a : Fin m → ℝ, gradient (eqLagr f c a) x = 0 →
    (∀ v ∈ (eqNormal c x).orthogonal, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (eqLagr f c a)) x v v) →
    ∃ r : ℝ, 0 < r ∧ ∀ y, eqFeas c y → y ≠ x → ‖y - x‖ < r → f x < f y

-- [REPAIR] Domain: the robust singular value bound is positive. Write k = 1/R directly as the nonnegative curvature bound, also covering flat constraints.
def eqGeometry {d m : ℕ} (c : Fin m → OptVec d → ℝ) (b : Fin m → ℝ) (α k : ℝ) : Prop :=
  0 < α ∧ (∀ i, 0 ≤ b i ∧ Differentiable ℝ (c i) ∧
    ∀ x y, ‖gradient (c i) x - gradient (c i) y‖ ≤ b i * ‖x - y‖) ∧
  (∀ x, eqFeas c x → ∀ a : OptVec m, α * ‖a‖ ≤ ‖∑ i, a i • gradient (c i) x‖) ∧
  k = Real.sqrt (∑ i, b i ^ 2 / α ^ 2)

-- [REPAIR] Domain: α > 0 for robust LICQ, k = 1/R includes zero curvature by continuity.
def claim_5 : Prop :=
  ∀ (d m : ℕ) (c : Fin m → OptVec d → ℝ) (b : Fin m → ℝ) (α k : ℝ),
    eqGeometry c b α k → ∀ x y, eqFeas c x → eqFeas c y →
    ‖(eqNormal c y).starProjection (x - y)‖ ≤ k / 2 * ‖x - y‖ ^ 2 ∧
    (k * ‖x - y‖ < 1 →
      ‖(eqNormal c y).starProjection (x - y)‖ ≤ k * ‖(eqNormal c y).orthogonal.starProjection (x - y)‖ ^ 2)

-- [REPAIR] Domain: α > 0 for robust LICQ, k = 1/R includes zero curvature by continuity.
def claim_6 : Prop :=
  ∀ (d m : ℕ) (c : Fin m → OptVec d → ℝ) (b : Fin m → ℝ) (α k : ℝ),
    eqGeometry c b α k → ∀ x y, eqFeas c x → eqFeas c y →
    ∀ v ∈ (eqNormal c x).orthogonal, ‖v‖ = 1 →
      ‖(eqNormal c y).starProjection v‖ ≤ k * ‖x - y‖

-- [REPAIR] Domain: α > 0 for robust LICQ, k = 1/R includes zero curvature by continuity.
def claim_7 : Prop :=
  ∀ (d m : ℕ) (c : Fin m → OptVec d → ℝ) (b : Fin m → ℝ) (α k : ℝ),
    eqGeometry c b α k → ∀ x y, eqFeas c x → eqFeas c y →
    ∀ v ∈ eqNormal c x, ‖v‖ = 1 →
      ‖(eqNormal c y).orthogonal.starProjection v‖ ≤ k * ‖x - y‖

-- [REPAIR] Domain: α > 0 for robust LICQ, k = 1/R includes zero curvature by continuity. [REPAIR] Generalization: all nearest points and signed steps, since the direction can be negated.
def claim_8 : Prop :=
  ∀ (d m : ℕ) (c : Fin m → OptVec d → ℝ) (b : Fin m → ℝ) (α k : ℝ),
    eqGeometry c b α k → ∀ y, eqFeas c y → ∀ (v : OptVec d), ‖v‖ = 1 → ∀ η : ℝ,
    let w₁ := y + η • v
    let w₂ := y + η • (eqNormal c y).orthogonal.starProjection v
    ∀ u, eqFeas c u → (∀ z, eqFeas c z → ‖w₁ - u‖ ^ 2 ≤ ‖w₁ - z‖ ^ 2) →
      ‖u - w₂‖ ≤ 4 * η ^ 2 * k

noncomputable def fourthLoss {d : ℕ} (x : OptVec d) : ℝ := -(∑ i, x i ^ 4)

noncomputable def sphereConstraint {d : ℕ} (x : OptVec d) : ℝ := ‖x‖ ^ 2 - 1

-- [REPAIR] Domain: bounds hold on the feasible unit sphere as specified before the lemma. Norms of derivatives are induced multilinear operator norms, in orthonormal coordinates.
def claim_9 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (x : OptVec d), ‖x‖ = 1 →
    |fourthLoss x| ≤ 1 ∧ ∀ p : ℕ, 1 ≤ p → p ≤ 3 →
      ‖iteratedFDeriv ℝ p fourthLoss x‖ ≤ C * Real.sqrt d ∧
      ‖iteratedFDeriv ℝ p sphereConstraint x‖ ≤ 2

noncomputable def smallCoord (d : ℕ) : ℝ := 1 / (10 * (d : ℝ)) ^ 4

noncomputable def sphereSlope {d : ℕ} (x : OptVec d) : OptVec d :=
  WithLp.toLp 2 fun i => 4 * (x i ^ 2 - ∑ j, x j ^ 4) * x i

noncomputable def sphereForm {d : ℕ} (x v : OptVec d) : ℝ :=
  ∑ i, (-12 * x i ^ 2 + 4 * ∑ j, x j ^ 4) * v i ^ 2

def sphereTangent {d : ℕ} (x v : OptVec d) : Prop := (∑ i, x i * v i) = 0

def sphereMinimum {d : ℕ} (x : OptVec d) : Prop :=
  ‖x‖ = 1 ∧ IsLocalMinOn fourthLoss {y : OptVec d | ‖y‖ = 1} x

def nearMinimum {d : ℕ} (x : OptVec d) (δ : ℝ) : Prop :=
  ∃ z : OptVec d, sphereMinimum z ∧ ‖x - z‖ ≤ δ ∧
    ∀ y : OptVec d, ‖y‖ = 1 → ‖y - z‖ ≤ 2 * δ →
      ∀ v : OptVec d, sphereTangent y v → ‖v‖ = 1 → 3 ≤ sphereForm y v

-- [REPAIR] Domain and sign: positive dimension for 7/d. As in the proof, use minimization of the negative quartic in the tensor basis, not minimization of the positive quartic. The closed feasible neighborhood includes its boundary. Only the norm of the displayed slope is used.
def claim_10 : Prop :=
  ∀ d : ℕ, 0 < d →
    (∀ x : OptVec d, sphereMinimum x ↔
      ∃ i : Fin d, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ j, x j = if j = i then s else 0) ∧
    (∀ x : OptVec d, ‖x‖ = 1 →
      4 * smallCoord d ^ 2 ≤ ‖sphereSlope x‖ ∨
      (∃ v : OptVec d, sphereTangent x v ∧ ‖v‖ = 1 ∧ sphereForm x v ≤ -7 / (d : ℝ)) ∨
      nearMinimum x (2 * (d : ℝ) * smallCoord d))

-- [REPAIR] Domain: d is positive for 7/d. The point is on the feasible sphere. The displayed slope and its negative have the same norm.
def claim_11 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ x : OptVec d, ‖x‖ = 1 → ‖sphereSlope x‖ ≤ 4 * smallCoord d ^ 2 →
    2 ≤ (Finset.univ.filter fun i => smallCoord d < |x i|).card →
    ∃ v : OptVec d, sphereTangent x v ∧ ‖v‖ = 1 ∧ sphereForm x v ≤ -7 / (d : ℝ)

-- [REPAIR] Domain: positive dimension, feasible sphere, and the closed feasible neighborhood as in the proof. The displayed slope is used only through its norm.
def claim_12 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ x : OptVec d, ‖x‖ = 1 → ‖sphereSlope x‖ ≤ 4 * smallCoord d ^ 2 →
    (Finset.univ.filter fun i => smallCoord d < |x i|).card = 1 →
    nearMinimum x (2 * (d : ℝ) * smallCoord d)

abbrev RowVec (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

noncomputable def rowConstraint {d : ℕ} (i : Fin d) (u : RowVec d) : ℝ :=
  (∑ k, u (i,k) ^ 2) - 1

def rowFeasible {d : ℕ} (u : RowVec d) : Prop := ∀ i, rowConstraint i u = 0

noncomputable def rowLoss {d : ℕ} (u : RowVec d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else ∑ k, (u (i,k) * u (j,k)) ^ 2

-- [REPAIR] Domain: feasible unit rows, in the paper's orthonormal tensor basis. Use the full ordered sum from the main text and induced multilinear derivative norms.
def claim_13 : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ (d : ℕ) (u : RowVec d), rowFeasible u →
    |rowLoss u| ≤ C * (1 + (d : ℝ)) ^ n ∧ ∀ p : ℕ, 1 ≤ p → p ≤ 3 →
      ‖iteratedFDeriv ℝ p rowLoss u‖ ≤ C * (1 + (d : ℝ)) ^ n ∧
      ∀ i : Fin d, ‖iteratedFDeriv ℝ p (rowConstraint i) u‖ ≤ 2

noncomputable def rowCut (d : ℕ) : ℝ := 1 / (10 * (d : ℝ)) ^ 6

noncomputable def rowPsi {d : ℕ} (u : RowVec d) (i k : Fin d) : ℝ :=
  ∑ j : Fin d, if j = i then 0 else u (j,k) ^ 2 - ∑ l, (u (i,l) * u (j,l)) ^ 2

noncomputable def rowSlope {d : ℕ} (u : RowVec d) : RowVec d :=
  WithLp.toLp 2 fun p => 2 * u p * rowPsi u p.1 p.2

noncomputable def rowForm {d : ℕ} (u v : RowVec d) : ℝ :=
  ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
    v (i,k) * (if i = j then 2 * rowPsi u i k else 4 * u (j,k) * u (i,k)) * v (j,k)

def rowTangent {d : ℕ} (u v : RowVec d) : Prop := ∀ i, (∑ k, u (i,k) * v (i,k)) = 0

def rowMinimum {d : ℕ} (u : RowVec d) : Prop :=
  rowFeasible u ∧ IsLocalMinOn rowLoss {y : RowVec d | rowFeasible y} u

def rowNear {d : ℕ} (u : RowVec d) (δ scale : ℝ) : Prop :=
  ∃ z : RowVec d, rowMinimum z ∧ ‖u - z‖ ≤ δ ∧
    ∀ y : RowVec d, rowFeasible y → ‖y - z‖ ≤ 2 * δ →
      ∀ v : RowVec d, rowTangent y v → ‖v‖ = 1 → 1 ≤ scale * rowForm y v

def rowStrict (d : ℕ) : Prop :=
  ∀ u : RowVec d, rowFeasible u →
    2 * rowCut d ^ 6 ≤ 2 * ‖rowSlope u‖ ∨
    (∃ v : RowVec d, rowTangent u v ∧ ‖v‖ = 1 ∧ 2 * rowForm u v ≤ -(rowCut d ^ 4 / 4)) ∨
    rowNear u (2 * (d : ℝ) * rowCut d) 2

def signedRows {d : ℕ} (u : RowVec d) : Prop :=
  ∃ σ : Equiv.Perm (Fin d), ∀ i : Fin d,
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ k, u (i,k) = if k = σ i then s else 0

-- [REPAIR] Domain and normalization: positive d, feasible rows in the tensor basis, closed feasible neighborhoods. The main objective is twice the appendix half-sum, so double its slope and Hessian, retaining the stated parameter bounds.
def claim_14 : Prop :=
  ∀ d : ℕ, 0 < d → rowStrict d ∧
    (∀ u : RowVec d, rowMinimum u ↔ signedRows u) ∧
    {u : RowVec d | rowMinimum u}.ncard = 2 ^ d * Nat.factorial d

-- [REPAIR] Domain and normalization: positive d, feasible rows, appendix half-sum. Compare distinct rows as required by the four-coordinate construction in the proof.
def claim_15 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ u : RowVec d, rowFeasible u → ‖rowSlope u‖ ≤ 2 * rowCut d ^ 6 →
    (∃ i j k : Fin d, i ≠ j ∧ rowCut d < |u (i,k)| ∧ rowCut d < |u (j,k)|) →
    ∃ v : RowVec d, rowTangent u v ∧ ‖v‖ = 1 ∧ rowForm u v ≤ -(rowCut d ^ 4 / 4)

-- [REPAIR] Domain and normalization: positive d, feasible rows, closed feasible neighborhoods, appendix half-sum. Disjointness compares distinct rows, as in the proof.
def claim_16 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ u : RowVec d, rowFeasible u → ‖rowSlope u‖ ≤ 2 * rowCut d ^ 6 →
    (∀ i j k : Fin d, i ≠ j → ¬ (rowCut d < |u (i,k)| ∧ rowCut d < |u (j,k)|)) →
    rowNear u (2 * (d : ℝ) * rowCut d) 1

-- [REPAIR] Domain and normalization: positive d, feasible rows, in the tensor basis. Use closed feasible neighborhoods and double the appendix derivatives for the full sum.
def claim_17 : Prop :=
  ∀ d : ℕ, 0 < d → rowStrict d ∧ ∀ u : RowVec d, rowMinimum u → signedRows u

end Audit.A10905
