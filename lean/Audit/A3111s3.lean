import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s3

def IsSpanningTreeMatrix (n : ℕ) (G : SimpleGraph (Fin n))
    (M : Fin n → Fin n → Bool) : Prop :=
  (∀ i : Fin n, M i i = false) ∧
  (∀ i j : Fin n, M i j = M j i) ∧
  (∀ i j : Fin n, M i j = true → G.Adj i j) ∧
  (∀ i j : Fin n, Relation.ReflTransGen (fun u v => M u v = true) i j) ∧
  (Finset.univ.sum (fun i : Fin n =>
    Finset.univ.sum (fun j : Fin n =>
      if M i j = true then (1 : ℕ) else 0))) = 2 * (n - 1)

noncomputable def spanningTreeCount (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  by
    classical
    exact Fintype.card {M : Fin n → Fin n → Bool // IsSpanningTreeMatrix n G M}

noncomputable def graphDegree (n : ℕ) (G : SimpleGraph (Fin n)) (i : Fin n) : ℝ :=
  by
    classical
    exact ((Finset.univ.filter (fun j : Fin n => G.Adj i j)).card : ℝ)

noncomputable def graphAdjacencyMatrix (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  by
    classical
    exact fun i j => if G.Adj i j then (1 : ℝ) else 0

noncomputable def graphDegreeMatrix (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  by
    classical
    exact fun i j => if i = j then graphDegree n G i else 0

noncomputable def graphLaplacianMatrix (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  graphDegreeMatrix n G - graphAdjacencyMatrix n G

noncomputable def principalMinor (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : ℝ :=
  Matrix.det (fun (a b : {j : Fin n // j ≠ i}) => M a.val b.val)

def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (G : SimpleGraph (Fin n)) (μ : Fin n → ℝ),
    Matrix.charpoly (graphLaplacianMatrix n G) =
        Finset.univ.prod (fun i : Fin n =>
          ((Polynomial.X : Polynomial ℝ) - Polynomial.C (μ i))) →
    (∀ i j : Fin n, i ≤ j → μ i ≤ μ j) →
    μ ⟨0, hn⟩ = 0 →
    ∀ i : Fin n,
      (spanningTreeCount n G : ℝ) = principalMinor n (graphLaplacianMatrix n G) i ∧
      (spanningTreeCount n G : ℝ) =
        (Finset.univ.prod (fun k : {k : Fin n // k ≠ (⟨0, hn⟩ : Fin n)} =>
          μ k.val)) / (n : ℝ)

end Audit.A3111s3
