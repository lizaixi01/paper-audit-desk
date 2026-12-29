import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10883

open MeasureTheory ProbabilityTheory

def auditDecomp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E → ℝ) (M B : Submodule ℝ E) : Prop :=
  M ≤ B ∧
  (∀ u, 0 ≤ R u) ∧ (∀ u, R u = 0 ↔ u = 0) ∧
  (∀ (a : ℝ) u, R (a • u) = |a| * R u) ∧
  (∀ u v, R (u + v) ≤ R u + R v) ∧
  (∀ u ∈ M, ∀ v ∈ B.orthogonal, R (u + v) = R u + R v)

def auditOpt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L R : E → ℝ) (x y : E) (r : ℝ) : Prop :=
  ConvexOn ℝ Set.univ L ∧ Differentiable ℝ L ∧ 0 < r ∧
  (∀ u, R u ≤ 1 → 2 * fderiv ℝ L x u ≤ r) ∧
  (∀ z, L y + r * R y ≤ L z + r * R z)

def auditCone {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : E → ℝ) (M B : Submodule ℝ E) (x d : E) : Prop :=
  R (B.orthogonal.starProjection d) ≤
    3 * R (B.starProjection d) + 4 * R (M.orthogonal.starProjection x)

def auditRSC {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L R : E → ℝ) (M B : Submodule ℝ E) (x : E) (k t : ℝ) : Prop :=
  0 < k ∧ ∀ d, auditCone R M B x d →
    k * ‖d‖ ^ 2 - t ^ 2 ≤ L (x + d) - L x - fderiv ℝ L x d

-- [REPAIR] IMPLICIT_GUARD: include zero in the ratio set for the zero space, whose Lipschitz constant is zero.
noncomputable def auditPsi {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E → ℝ) (B : Submodule ℝ E) : ℝ :=
  sSup (insert 0 {a : ℝ | ∃ u ∈ B, u ≠ 0 ∧ a = R u / ‖u‖})

-- [REPAIR] SAFE_GENERALIZATION: use any finite dimensional real inner product space and reference x for the fixed data loss. This includes every population minimizer.
def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L R : E → ℝ) (M B : Submodule ℝ E) (x y : E) (r : ℝ),
    auditDecomp R M B → auditOpt L R x y r → auditCone R M B x (y - x)

-- [REPAIR] SAFE_GENERALIZATION: use any finite dimensional real inner product space and any x for fixed data, including every population minimizer. Only the value t of the tolerance at x is used.
-- [REPAIR] IMPLICIT_GUARD: the compatibility constant of the zero space is zero by the Lipschitz interpretation.
def claim_2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L R : E → ℝ) (M B : Submodule ℝ E) (x y : E) (r k t : ℝ),
    auditDecomp R M B → auditOpt L R x y r → auditRSC L R M B x k t →
    ‖y - x‖ ^ 2 ≤ 9 * (r ^ 2 / k ^ 2) * (auditPsi R B) ^ 2 +
      r / k * (2 * t ^ 2 + 4 * R (M.orthogonal.starProjection x))

-- [REPAIR] SAFE_GENERALIZATION: fixed data and arbitrary reference x in any finite dimensional real inner product space include the population minimizer case.
-- [REPAIR] IMPLICIT_GUARD: set compatibility to zero on the zero space as for a Lipschitz constant.
-- Equations (25a) and (25b) use the displayed powers verbatim.
def claim_3 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L R : E → ℝ) (M B : Submodule ℝ E) (x y : E) (r k : ℝ),
    auditDecomp R M B → auditOpt L R x y r → x ∈ M → auditRSC L R M B x k 0 →
    ‖y - x‖ ≤ 9 * (r ^ 2 / k) * (auditPsi R B) ^ 2 ∧
    R (y - x) ≤ 12 * (r / k) * (auditPsi R B) ^ 2

noncomputable def auditSq {p : ℕ} (v : Fin p → ℝ) : ℝ := ∑ j, v j ^ 2

noncomputable def auditOne {p : ℕ} (v : Fin p → ℝ) : ℝ := ∑ j, |v j|

noncomputable def auditOn {p : ℕ} (S : Finset (Fin p)) (v : Fin p → ℝ) : ℝ :=
  ∑ j ∈ S, |v j|

-- [REPAIR] TYPO_FIX: in (33) the threshold t and the quantified delta are the same positive real as in the tail bound in the proof.
def auditNoise {n : ℕ} (μ : Measure (Fin n → ℝ)) (σ : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ 0 < σ ∧
  (∀ i, Integrable (fun w => w i) μ ∧ (∫ w, w i ∂μ) = 0) ∧
  ∀ v : Fin n → ℝ, auditSq v = 1 → ∀ t : ℝ, 0 < t →
    μ.real {w | t ≤ |∑ i, v i * w i|} ≤ 2 * Real.exp (-(t ^ 2) / (2 * σ ^ 2))

def auditCols {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ j, Real.sqrt (auditSq (fun i => X i j)) / Real.sqrt n ≤ 1

def auditLasso {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (x : Fin p → ℝ) (w : Fin n → ℝ) (r : ℝ) (y : Fin p → ℝ) : Prop :=
  let z := X.mulVec x + w
  ∀ b, auditSq (z - X.mulVec y) / (2 * (n : ℝ)) + r * auditOne y ≤
       auditSq (z - X.mulVec b) / (2 * (n : ℝ)) + r * auditOne b

-- [REPAIR] IMPLICIT_GUARD: n,p are positive sample and coordinate counts for division and log. The positive penalty is required by (27).
-- [REPAIR] TYPO_FIX: (33) uses one positive threshold throughout as in the proof.
-- [REPAIR] SAFE_GENERALIZATION: take the tail constants uniform and express high probability by a measurable event on which all minimizers obey both bounds.
def claim_4 : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
  ∀ (n p s : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (x : Fin p → ℝ)
    (μ : Measure (Fin n → ℝ)) (σ k : ℝ),
    0 < n → 0 < p → 0 < k → auditNoise μ σ → auditCols X →
    let S := Finset.univ.filter (fun j => x j ≠ 0)
    S.card ≤ s →
    (∀ d, auditOn Sᶜ d ≤ 3 * auditOn S d → k * auditSq d ≤ auditSq (X.mulVec d) / n) →
    let a := Real.log p / n
    let r := 4 * σ * Real.sqrt a
    0 < r →
    ∃ A : Set (Fin n → ℝ), MeasurableSet A ∧ 1 - c₁ * Real.exp (-c₂ * n * r ^ 2) ≤ μ.real A ∧
    ∀ w ∈ A, ∀ y, auditLasso X x w r y →
      auditSq (y - x) ≤ 64 * σ ^ 2 / k ^ 2 * (s * a) ∧
      auditOne (y - x) ≤ 24 * σ / k * s * Real.sqrt a

def auditWeak {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (x : Fin p → ℝ) (μ : Measure (Fin n → ℝ)) (σ k₁ k₂ q R : ℝ) : Prop :=
  0 < n ∧ 0 < p ∧ auditNoise μ σ ∧ auditCols X ∧
  0 < k₁ ∧ 0 < k₂ ∧ 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ R ∧
  (∑ j, if x j = 0 then (0 : ℝ) else |x j| ^ q) ≤ R ∧
  Real.sqrt R * (Real.log p / n) ^ ((1 : ℝ) / 2 - q / 4) ≤ 1 ∧
  ∀ d, k₁ * auditSq d - k₂ * (Real.log p / n) * auditOne d ^ 2 ≤ auditSq (X.mulVec d) / n

-- [REPAIR] IMPLICIT_GUARD: n,p positive for the sample ratio and log. Use the positive penalty from (27) and allow radius zero.
-- [REPAIR] TYPO_FIX: (33) uses one threshold as in the tail calculation.
-- [REPAIR] SAFE_GENERALIZATION: witness the probability bound by a measurable event common to every minimizer.
def claim_5 : Prop :=
  ∃ c₀ c₁ c₂ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧
  ∀ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (x : Fin p → ℝ)
    (μ : Measure (Fin n → ℝ)) (σ k₁ k₂ q R : ℝ),
    auditWeak X x μ σ k₁ k₂ q R →
    let a := Real.log p / n
    let r := 4 * σ * Real.sqrt a
    0 < r →
    ∃ A : Set (Fin n → ℝ), MeasurableSet A ∧ 1 - c₁ * Real.exp (-c₂ * n * r ^ 2) ≤ μ.real A ∧
    ∀ w ∈ A, ∀ y, auditLasso X x w r y →
      auditSq (y - x) ≤ c₀ * R * (σ ^ 2 / k₁ ^ 2 * a) ^ (1 - q / 2)

-- [REPAIR] IMPLICIT_GUARD: n,p positive for division and log. Positive penalty and threshold are prescribed by (27) and (37).
-- [REPAIR] TYPO_FIX: identify the threshold variables in (33) as in the tail calculation.
-- The quadratic RSC uses the explicit expression of Section 4.1, with denominator n.
def claim_6 : Prop :=
  ∀ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (x : Fin p → ℝ)
    (μ : Measure (Fin n → ℝ)) (σ k₁ k₂ q R : ℝ),
    auditWeak X x μ σ k₁ k₂ q R →
    let r := 4 * σ * Real.sqrt (Real.log p / n)
    0 < r →
    let S := Finset.univ.filter (fun j => r / k₁ < |x j|)
    9 * k₂ * S.card * Real.log p < n →
    ∀ d, auditOn Sᶜ d ≤ 3 * auditOn S d + 4 * auditOn Sᶜ x →
      k₁ / 4 * auditSq d - 8 * k₂ * (Real.log p / n) * (auditOn Sᶜ x) ^ 2 ≤
        auditSq (X.mulVec d) / n

-- b is reciprocal to the exponent, so b = 0 is the infinity norm.
noncomputable def auditBlock {p N : ℕ} (g : Fin p → Fin N) (b : ℝ)
    (v : Fin p → ℝ) (i : Fin N) : ℝ :=
  let G := Finset.univ.filter (fun j => g j = i)
  if b = 0 then sSup {a : ℝ | ∃ j ∈ G, a = |v j|}
  else (∑ j ∈ G, |v j| ^ b⁻¹) ^ b

noncomputable def auditRho {p N : ℕ} (g : Fin p → Fin N) (b : ℝ) (n : ℕ) : ℝ :=
  ∫ e : EuclideanSpace ℝ (Fin p),
    sSup (Set.range (fun i => auditBlock g (1 - b) (fun j => e j) i / Real.sqrt n))
      ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))

-- [REPAIR] IMPLICIT_GUARD: dimensions and group count are positive so division and finite maxima are defined. Surjectivity implements a partition into nonempty groups.
-- [REPAIR] SAFE_GENERALIZATION: take the probability constants uniform, and both RE coefficients fixed by the covariance before choosing the group partition, exponent or sample size. Require a measurable success event.
def claim_7 : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
  ∀ (p : ℕ) (C : Matrix (Fin p) (Fin p) ℝ), 0 < p → C.PosDef →
    ∃ k₁ k₂ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧
    ∀ (n N : ℕ) (g : Fin p → Fin N) (b : ℝ),
      0 < n → 0 < N → Function.Surjective g → 0 ≤ b → b ≤ 1 / 2 →
      let μ := Measure.pi (fun _ : Fin n => multivariateGaussian 0 C)
      ∃ A : Set (Fin n → EuclideanSpace ℝ (Fin p)), MeasurableSet A ∧
        1 - c₁ * Real.exp (-c₂ * n) < μ.real A ∧
        ∀ X ∈ A, ∀ d : Fin p → ℝ,
          k₁ * auditSq d - k₂ * (auditRho g b n) ^ 2 * (∑ i, auditBlock g b d i) ^ 2 ≤
            (∑ i, (∑ j, X i j * d j) ^ 2) / (n : ℝ)

end Audit.A10883
