import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4299s33

def maxDeg (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  Finset.sup Finset.univ (fun v => G.degree v)

noncomputable def minDeg (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  sInf (Set.range (fun v => G.degree v))

def Irregular (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∃ u : Fin n, ∃ v : Fin n, G.degree u ≠ G.degree v

def Subregular (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  maxDeg n G - minDeg n G = 1 ∧
  ∃ u : Fin n, ∀ v : Fin n, ∀ w : Fin n, v ≠ u → w ≠ u → G.degree v = G.degree w

def SingleVertexOfMinDegree (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∃ u : Fin n, G.degree u = minDeg n G ∧ ∀ v : Fin n, v ≠ u → G.degree v = maxDeg n G

def factorStep (nn k : ℝ) : Prop :=
  -2 / (nn * (k + 2)) + (1 / nn ^ 2) * ((k + 1) / (k + 2)) ^ 2
      + (k - 1) / (nn * (nn - 1) * (k + 2))
    = (1 / (nn ^ 2 * (k + 2))) *
      (-2 * nn + 2 * k + 1 + 1 / (k + 2) + (k - 1) / (nn - 1))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ n →
    Irregular n G →
    Subregular n G →
    SingleVertexOfMinDegree n G →
    maxDeg n G ≤ n - 2 →
    factorStep (n : ℝ) (maxDeg n G : ℝ)

end Audit.A4299s33
