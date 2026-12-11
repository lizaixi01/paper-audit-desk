import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace Audit.A2402

open Finset
open scoped BigOperators

abbrev Vertex {t : Nat} (size : Fin t → Nat) := Σ i : Fin t, Fin (size i)

noncomputable def distancePencil {t : Nat} (size : Fin t → Nat) (x : ℝ) :
    Matrix (Vertex size) (Vertex size) ℝ :=
  fun i j => if i = j then x else if i.1 = j.1 then -4 else -1

noncomputable def printedPolynomial {t : Nat} (size : Fin t → Nat) (x : ℝ) : ℝ :=
  let n := ∑ i, size i
  let term := fun i => x + 4 - 3 * (size i : ℝ)
  (x + 4)^(n-t) *
    ((∏ i, term i) - ∑ i, (size i : ℝ) * ∏ j ∈ (univ : Finset (Fin t)).erase i, term j)

def claim_1 : Prop :=
  ∀ (t : Nat) (size : Fin t → Nat), 2 ≤ t → (∀ i, 0 < size i) →
    ∀ x : ℝ, (distancePencil size x).det = printedPolynomial size x

end Audit.A2402
