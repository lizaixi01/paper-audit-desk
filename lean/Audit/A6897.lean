import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6897

open scoped BigOperators Topology
open Filter

/- Auxiliary definitions and statements for arXiv math/0611932.
   The labels follow the numbering of the published version. -/

/-- All times appearing in the delayed asynchronous model: update times and
delayed instants. -/
def delayedTimes (n : ℕ) (t : Fin n → ℤ → ℝ) (tau : Fin n → ℤ → Fin n → ℝ)
    (N : Fin n → ℤ → Set (Fin n)) : Set ℝ :=
  {s | (∃ (i : Fin n) (k : ℤ), t i k = s) ∨
       (∃ (i : Fin n) (k : ℤ) (j : Fin n), j ∈ N i k ∧ t i k - tau i k j = s)}

/-- Lemma 2: in the delayed asynchronous system the merged time sequence has at
most m n (K (n - 1) + 1) elements in each update interval, where
m = (floor (tauu / taul) + 1) (n - 1) + 1. -/
def claim_4 : Prop :=
  ∀ (n : ℕ) (K : ℕ) (taul tauu : ℝ) (t : Fin n → ℤ → ℝ)
    (tau : Fin n → ℤ → Fin n → ℝ) (N : Fin n → ℤ → Set (Fin n)),
    0 < taul →
    (∀ (i : Fin n) (k : ℤ), taul ≤ t i (k + 1) - t i k) →
    (∀ (i : Fin n) (k : ℤ), t i (k + 1) - t i k ≤ tauu) →
    (∀ (i : Fin n) (k : ℤ) (j : Fin n), j ∈ N i k → 0 ≤ tau i k j) →
    (∀ (i : Fin n) (k : ℤ) (j : Fin n), j ∈ N i k → tau i k j ≤ (K : ℝ) * taul) →
    (∀ (i : Fin n) (k : ℤ), (N i k).ncard ≤ n - 1) →
    ∀ (i : Fin n) (k : ℤ),
      (delayedTimes n t tau N ∩ Set.Ico (t i k) (t i (k + 1))).ncard
        ≤ ((Nat.floor (tauu / taul) + 1) * (n - 1) + 1) * n * (K * (n - 1) + 1)

/-- A stochastic matrix: nonnegative entries and all row sums equal to one. -/
def IsStochastic {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 1

/-- An SIA matrix as defined in the paper: stochastic and ergodic, that is,
the powers converge to a rank-one matrix with rows f. -/
def IsSIA {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  IsStochastic A ∧ ∃ f : Fin r → ℝ, ∀ i j, Tendsto (fun k : ℕ => (A ^ k) i j) atTop (𝓝 (f j))

/-- A scrambling matrix: every two rows have a common strictly positive entry.
Equivalently lambda(A) < 1 for the coefficient lambda of the paper. -/
def IsScrambling {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∀ i1 i2, 0 < ∑ j, min (A i1 j) (A i2 j)

/-- The number of types of r x r SIA matrices, where the type records which
entries are strictly positive. -/
noncomputable def numSIA (r : ℕ) : ℕ :=
  Nat.card {p : Fin r → Fin r → Bool //
    ∃ A : Matrix (Fin r) (Fin r) ℝ, IsSIA A ∧ ∀ i j, p i j = true ↔ 0 < A i j}

/-- The product of A over the half-open index range [k1, k2). -/
def matProd {r : ℕ} (A : ℕ → Matrix (Fin r) (Fin r) ℝ) (k1 k2 : ℕ) :
    Matrix (Fin r) (Fin r) ℝ :=
  ((List.range (k2 - k1)).map (fun i => A (k1 + i))).prod

/-- Lemma 5: a product of more than num(r) SIA matrices, all of whose
sub-products are SIA, is scrambling. -/
def claim_5 : Prop :=
  ∀ (r k : ℕ) (A : ℕ → Matrix (Fin r) (Fin r) ℝ),
    (∀ i, 1 ≤ i → i ≤ k → IsSIA (A i)) →
    (∀ k1 k2, 1 ≤ k1 → k1 < k2 → k2 ≤ k → IsSIA (matProd A k1 (k2 + 1))) →
    numSIA r < k →
    IsScrambling (matProd A 1 (k + 1))

/-- The graph G(A) of a matrix: an edge from j to i when A i j is positive. -/
def graphEdge {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Fin n → Fin n → Prop :=
  fun j i => 0 < A i j

/-- Reachability in the graph G(A). -/
def graphReach {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) : Prop :=
  Relation.ReflTransGen (graphEdge A) a b

/-- Membership in Gamma_s: the graph has a spanning tree rooted at a vertex with
a self-loop. -/
def InGammaS {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ root : Fin n, 0 < A root root ∧ ∀ v, graphReach A root v

/-- Lemma 6: a stochastic matrix in Gamma_s is SIA. -/
def claim_6 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsStochastic A → InGammaS A → IsSIA A

end Audit.A6897
