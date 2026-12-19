import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8423

/-- The entry of the Hermitian adjacency matrix on a cycle edge:
`0` codes a digon (entry `1`), `1` codes a forward arc (entry `i`),
`2` codes a backward arc (entry `-i`). -/
def edgeVal : Fin 3 → ℂ := ![1, Complex.I, -Complex.I]

/-- Hermitian adjacency matrix of a digraph whose underlying graph is the
`n`-cycle, with vertices labelled cyclically by `Fin n` and the type of the
edge from `i` to `i + 1` given by `e i`: `H i (i+1) = edgeVal (e i)` and
`H (i+1) i` is its conjugate. Every digraph whose underlying graph is
isomorphic to `C_n` is, after a cyclic renaming of its vertices, of
this form, and renaming the vertices does not change the characteristic polynomial. -/
def cycleH (n : ℕ) (e : Fin n → Fin 3) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if j.val = (i.val + 1) % n then edgeVal (e i)
    else if i.val = (j.val + 1) % n then star (edgeVal (e j))
    else 0

/-- The undirected cycle `C_n`: every cycle edge is a digon. -/
def patCn (n : ℕ) : Fin n → Fin 3 := fun _ => 0

/-- `C̃_n`: `D_n` with one arc reversed. -/
def patCt (n : ℕ) : Fin n → Fin 3 := fun i => if i.val = 0 then 2 else 1

/-- `C̃_n'`: `D_n` with one arc replaced by a digon. -/
def patCtp (n : ℕ) : Fin n → Fin 3 := fun i => if i.val = 0 then 0 else 1

/-- `C̃_n''`: `D_n` with two consecutive arcs replaced, the first reversed
and the second made into a digon. -/
def patCtpp (n : ℕ) : Fin n → Fin 3 :=
  fun i => if i.val = 0 then 2 else if i.val = 1 then 0 else 1

/-- Proposition 8.8 (prop:c_n): every digraph whose underlying graph is
isomorphic to the `n`-cycle `C_n` is `H`-cospectral to one of `C_n`,
`C̃_n`, `C̃_n'` (when `n` is even), and `C̃_n''` (when `n` is odd).
`H`-cospectral means having the same characteristic polynomial (paper §2).
The bound `3 ≤ n` is the implicit range of the `n`-cycle. -/
def claim_1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ e : Fin n → Fin 3,
    (cycleH n e).charpoly = (cycleH n (patCn n)).charpoly
      ∨ (cycleH n e).charpoly = (cycleH n (patCt n)).charpoly
      ∨ (Even n ∧ (cycleH n e).charpoly = (cycleH n (patCtp n)).charpoly)
      ∨ (Odd n ∧ (cycleH n e).charpoly = (cycleH n (patCtpp n)).charpoly)

end Audit.A8423
