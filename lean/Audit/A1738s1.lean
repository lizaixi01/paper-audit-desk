import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1738s1

noncomputable def adjacencyMatrix (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    letI := Classical.propDecidable (G.Adj i j)
    if G.Adj i j then (1 : ℝ) else 0

noncomputable def vertexDegree (n : ℕ) (G : SimpleGraph (Fin n)) (i : Fin n) : ℕ :=
  letI := Classical.decPred (fun j : Fin n => G.Adj i j)
  (Finset.univ.filter (fun j : Fin n => G.Adj i j)).card

noncomputable def degreeMatrix (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i : Fin n => (vertexDegree n G i : ℝ))

noncomputable def sqrtDegreeMatrix (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i : Fin n => Real.sqrt (vertexDegree n G i : ℝ))

noncomputable def normalizedLaplacian (n : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    letI := Classical.propDecidable (G.Adj i j)
    if i = j then
      if vertexDegree n G i = 0 then (0 : ℝ) else 1
    else if G.Adj i j then
      -((1 : ℝ) / Real.sqrt ((vertexDegree n G i : ℝ) * (vertexDegree n G j : ℝ)))
    else 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (lam : ℝ),
    Matrix.det (adjacencyMatrix n G + ((-lam - 1) • degreeMatrix n G)) =
        Matrix.det ((adjacencyMatrix n G - degreeMatrix n G) - (lam • degreeMatrix n G)) ∧
      Matrix.det ((adjacencyMatrix n G - degreeMatrix n G) - (lam • degreeMatrix n G)) =
        Matrix.det (sqrtDegreeMatrix n G *
          (normalizedLaplacian n G - (lam • (1 : Matrix (Fin n) (Fin n) ℝ))) *
          sqrtDegreeMatrix n G) ∧
      Matrix.det (sqrtDegreeMatrix n G *
          (normalizedLaplacian n G - (lam • (1 : Matrix (Fin n) (Fin n) ℝ))) *
          sqrtDegreeMatrix n G) =
        (∏ i : Fin n, (vertexDegree n G i : ℝ)) *
          Matrix.det (normalizedLaplacian n G -
            (lam • (1 : Matrix (Fin n) (Fin n) ℝ)))

end Audit.A1738s1
