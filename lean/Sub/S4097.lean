import Audit.A4063
import Audit.A4063s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4097

open Audit.A4063 Audit.A4063s1
open scoped Classical
open Finset

theorem reverse_matrix {n : ℕ} (D : Fin n → Fin n → Prop) :
    adjacency (reversed D) = (adjacency D).transpose := rfl

noncomputable def matrix_of_relation {n : ℕ} (D : Fin n → Fin n → Prop)
    (h : ∀ v, ¬ D v v) : MixedGraph n where
  H := adjacency D
  hermitian := by
    ext i j
    change star (mixedEntry (D j i) (D i j)) = mixedEntry (D i j) (D j i)
    by_cases a : D i j <;> by_cases b : D j i <;> simp [mixedEntry, a, b]
  entries := by
    intro i j
    by_cases a : D i j <;> by_cases b : D j i <;> simp [adjacency, mixedEntry, a, b]
  diag := by
    intro i
    simp [adjacency, mixedEntry, h]

def read_arcs {n : ℕ} (D : MixedGraph n) (i j : Fin n) : Prop :=
  D.H i j = 1 ∨ D.H i j = Complex.I

theorem read_irrefl {n : ℕ} (D : MixedGraph n) (i : Fin n) : ¬ read_arcs D i i := by
  simp [read_arcs, D.diag, Ne.symm Complex.I_ne_zero]

theorem read_back {n : ℕ} (D : MixedGraph n) : adjacency (read_arcs D) = D.H := by
  have hi : Complex.I ≠ 1 := by
    intro e
    simpa using congrArg Complex.im e
  have hj : -Complex.I ≠ 1 := by
    intro e
    simpa using congrArg Complex.im e
  have hk : -Complex.I ≠ Complex.I := by
    intro e
    have h := congrArg Complex.im e
    norm_num at h
  ext i j
  have hc : D.H j i = star (D.H i j) := (congrFun (congrFun D.hermitian j) i).symm
  rcases D.entries i j with r|r|r|r <;>
    simp [adjacency, read_arcs, hc, r, mixedEntry, Ne.symm Complex.I_ne_zero, hi, hj, hk]

theorem solution : Audit.A4063.claim_1 ↔ Audit.A4063s1.claim_1 := by
  constructor
  · intro h n D hd
    rw [reverse_matrix]
    exact h n (matrix_of_relation D hd)
  · intro h n D
    have h' := h n (read_arcs D) (read_irrefl D)
    rw [reverse_matrix, read_back] at h'
    exact h'

end Sub.S4097
