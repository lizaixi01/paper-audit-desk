import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2223s1

open Complex Polynomial

/-- The arc set of a digraph on a finite vertex type, as a decidable relation. -/
def arcRel (n : ℕ) (E : Fin n → Fin n → Prop) [DecidableRel E] : Fin n → Fin n → Prop := E

/-- Hermitian adjacency matrix of a digraph with arc set `E`:
`H(u,v) = 1` if `uv` and `vu` are arcs, `i` if `uv` is an arc and `vu` is not,
`-i` if `uv` is not an arc and `vu` is, and `0` otherwise. -/
noncomputable def hermitianAdj (n : ℕ) (E : Fin n → Fin n → Prop) [DecidableRel E] :
    Matrix (Fin n) (Fin n) ℂ :=
  fun u v =>
    if E u v ∧ E v u then 1
    else if E u v then Complex.I
    else if E v u then -Complex.I
    else 0

/-- The directed cycle `D_n` on `n` vertices: arcs `v_j v_{j+1}`, indices mod `n`. -/
def directedCycleArc (n : ℕ) : Fin n → Fin n → Prop :=
  fun u v => (v.val = (u.val + 1) % n)

instance (n : ℕ) : DecidableRel (directedCycleArc n) := by
  unfold directedCycleArc
  infer_instance

/-- `C̃_n''`: obtained from `D_n` by replacing two consecutive arcs, the first one by
reversing the arc, and the second one by adding the reverse arc (making it a digon).
Here the two consecutive arcs are `v_0 v_1` and `v_1 v_2`. -/
def modifiedCycleDoublePrimeArc (n : ℕ) : Fin n → Fin n → Prop :=
  fun u v =>
    (directedCycleArc n u v ∧ ¬(u.val = 0 ∧ v.val = 1 % n))
    ∨ (u.val = 1 % n ∧ v.val = 0)
    ∨ (u.val = 2 % n ∧ v.val = 1 % n)

instance (n : ℕ) : DecidableRel (modifiedCycleDoublePrimeArc n) := by
  unfold modifiedCycleDoublePrimeArc
  infer_instance

noncomputable def hermitianAdjModifiedCycleFive : Matrix (Fin 5) (Fin 5) ℂ :=
  hermitianAdj 5 (modifiedCycleDoublePrimeArc 5)

/-- Table `tab:c5s`, last row, and the following corollary: the digraph `C̃_5''`
has characteristic polynomial `t^5 - 5t^3 + 5t + 2` and `2` as an `H`-eigenvalue. -/
def claim_1 : Prop :=
  Matrix.charpoly hermitianAdjModifiedCycleFive =
    (Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 5 * Polynomial.X + 2 : Polynomial ℂ)
  ∧ ∃ v : Fin 5 → ℂ, v ≠ 0 ∧ hermitianAdjModifiedCycleFive.mulVec v = (2 : ℂ) • v

end Audit.A2223s1
