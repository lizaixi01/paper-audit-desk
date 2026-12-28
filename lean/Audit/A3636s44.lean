import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s44

open scoped BigOperators

structure SignedGraph (V E : Type*) where
  left : E → V
  right : E → V
  no_loop : ∀ e : E, left e ≠ right e
  simple : ∀ e f : E,
    ((left e = left f ∧ right e = right f) ∨
      (left e = right f ∧ right e = left f)) → e = f
  sign : E → ℝ
  sign_value : ∀ e : E, sign e = 1 ∨ sign e = -1

noncomputable def adjacencyEntry {V E : Type*} [Fintype E]
    (sg : SignedGraph V E) (i j : V) : ℝ :=
  letI : DecidableEq V := Classical.decEq V
  ∑ e : E,
    if (sg.left e = i ∧ sg.right e = j) ∨
        (sg.left e = j ∧ sg.right e = i) then
      sg.sign e
    else 0

noncomputable def vertexDegree {V E : Type*} [Fintype E]
    (sg : SignedGraph V E) (i : V) : ℝ :=
  letI : DecidableEq V := Classical.decEq V
  ∑ e : E, if sg.left e = i ∨ sg.right e = i then (1 : ℝ) else 0

noncomputable def adjacencyMatrix {V E : Type*} [Fintype E]
    (sg : SignedGraph V E) : Matrix V V ℝ :=
  fun i j => adjacencyEntry sg i j

noncomputable def laplacianMatrix {V E : Type*} [Fintype E]
    (sg : SignedGraph V E) : Matrix V V ℝ :=
  fun i j =>
    letI : DecidableEq V := Classical.decEq V
    (if i = j then vertexDegree sg i else 0) - adjacencyEntry sg i j

noncomputable def incidenceEntry {V E : Type*}
    (sg : SignedGraph V E) (i : V) (e : E) : ℝ :=
  letI : DecidableEq V := Classical.decEq V
  if i = sg.left e then (1 : ℝ)
  else if i = sg.right e then -sg.sign e
  else 0

noncomputable def incidenceMatrix {V E : Type*}
    (sg : SignedGraph V E) : Matrix V E ℝ :=
  fun i e => incidenceEntry sg i e

def IsPositiveSemidefinite {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) : Prop :=
  (∀ i j : V, M i j = M j i) ∧
    ∀ x : V → ℝ,
      0 ≤ ∑ i : V, x i * (∑ j : V, M i j * x j)

def claim_1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E],
    ∀ sg : SignedGraph V E,
      IsPositiveSemidefinite (laplacianMatrix sg)

end Audit.A3636s44
