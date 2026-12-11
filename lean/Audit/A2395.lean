import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Real.Basic

set_option autoImplicit false

namespace Audit.A2395

noncomputable def adjacency {n : ℕ} (edges : List (Fin n × Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if edges.contains (i,j) || edges.contains (j,i) then 1 else 0

noncomputable def graphL : Matrix (Fin 6) (Fin 6) ℝ :=
  adjacency [(0,1),(0,2),(0,3),(3,4),(3,5),(4,5)]

noncomputable def graphT : Matrix (Fin 7) (Fin 7) ℝ :=
  adjacency [(0,1),(0,2),(1,2),(1,3),(2,3),(3,4),(3,5),(3,6)]

noncomputable def orderedSpectrum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : List ℝ :=
  M.charpoly.roots.sort (fun x y => y ≤ x)

def claim_1 : Prop :=
  ∃ t : ℝ, (orderedSpectrum graphL)[1]? = some t ∧ 251/200 ≤ t ∧ t ≤ 253/200

def claim_2 : Prop :=
  ∃ t : ℝ, (orderedSpectrum graphT)[1]? = some t ∧ 235/200 ≤ t ∧ t ≤ 237/200

end Audit.A2395
