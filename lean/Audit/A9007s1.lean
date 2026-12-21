import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9007s1

/-- Total size sigma_j = t_j + p_j of job j. -/
def jobSize {n : ℕ} (t p : Fin n → ℝ) (j : Fin n) : ℝ :=
  t j + p j

/-- Maximum m_j = max(t_j, p_j) of test time and processing time of job j. -/
def jobMax {n : ℕ} (t p : Fin n → ℝ) (j : Fin n) : ℝ :=
  max (t j) (p j)

/-- Definition 3 (imbalanced job): m_j >= mu * min(t_j, p_j). -/
def isImbalanced {n : ℕ} (μ : ℝ) (t p : Fin n → ℝ) (j : Fin n) : Prop :=
  jobMax t p j ≥ μ * min (t j) (p j)

/-- Definition 4 (red arc jk): arc directed from j to k (j != k and sigma_j < sigma_k)
such that j is imbalanced, m_j >= t_k >= nu * m_j, and p_k >= nu * t_k. -/
def isRedArc {n : ℕ} (μ ν : ℝ) (t p : Fin n → ℝ) (j k : Fin n) : Prop :=
  j ≠ k ∧ jobSize t p j < jobSize t p k ∧
    isImbalanced μ t p j ∧
    jobMax t p j ≥ t k ∧ t k ≥ ν * jobMax t p j ∧
    p k ≥ ν * t k

/-- V_R: jobs with at least one incoming red arc. -/
def hasIncomingRed {n : ℕ} (μ ν : ℝ) (t p : Fin n → ℝ) (k : Fin n) : Prop :=
  ∃ j : Fin n, isRedArc μ ν t p j k

/-- P(k): jobs r in V_R coming before k in non-decreasing test-time order that share
at least one incoming red-arc neighbor in N^-(k). -/
def inPrevRed {n : ℕ} (μ ν : ℝ) (t p : Fin n → ℝ) (k r : Fin n) : Prop :=
  hasIncomingRed μ ν t p r ∧ t r < t k ∧
    ∃ j : Fin n, isRedArc μ ν t p j k ∧ isRedArc μ ν t p j r

/-- WLOG distinctness assumption of Section 3.2: no two values among all test times,
processing times, and total sizes are equal. -/
def allValuesDistinct {n : ℕ} (t p : Fin n → ℝ) : Prop :=
  (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ →
    t j₁ ≠ t j₂ ∧ p j₁ ≠ p j₂ ∧ jobSize t p j₁ ≠ jobSize t p j₂ ∧ t j₁ ≠ p j₂) ∧
  (∀ j : Fin n, t j ≠ p j ∧ t j ≠ jobSize t p j ∧ p j ≠ jobSize t p j)

/-- Standing parameter conditions from Definitions 3 and 4:
mu > 1, 0 < nu < 1, mu > 1 / nu, and 1 + 1 / mu <= nu + nu^2. -/
def validParams (μ ν : ℝ) : Prop :=
  1 < μ ∧ 0 < ν ∧ ν < 1 ∧ 1 / ν < μ ∧ 1 + 1 / μ ≤ ν + ν ^ 2

/-- Lemma 3.4 (PDF Lemma 8, lem:intprefix): For any job k with incoming red arcs and
r in P(k), (1) N^-(k) cap N^-(r) is a (not necessarily proper) initial segment of N^-(k) in the
ordering of V_I by non-decreasing m_j, and (2) N^-(r) contains no vertex in V_I coming
after N^-(k). -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (t p : Fin n → ℝ) (μ ν : ℝ),
    (∀ j : Fin n, 0 ≤ t j) →
    (∀ j : Fin n, 0 ≤ p j) →
    allValuesDistinct t p →
    validParams μ ν →
    ∀ (k r : Fin n),
      hasIncomingRed μ ν t p k →
      inPrevRed μ ν t p k r →
      (∀ j₁ j₂ : Fin n,
        isRedArc μ ν t p j₁ k → isRedArc μ ν t p j₂ k →
        jobMax t p j₁ ≤ jobMax t p j₂ →
        isRedArc μ ν t p j₂ r → isRedArc μ ν t p j₁ r) ∧
      (∀ j : Fin n,
        isImbalanced μ t p j →
        (∀ j' : Fin n, isRedArc μ ν t p j' k → jobMax t p j' < jobMax t p j) →
        ¬ isRedArc μ ν t p j r)

end Audit.A9007s1
