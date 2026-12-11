import Mathlib

set_option autoImplicit false

namespace Audit.A2223s1

def lastRowArcs (u v : Fin 5) : Prop :=
  (u = 1 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨
  (u = 2 ∧ v = 1) ∨
  (u = 2 ∧ v = 3) ∨
  (u = 3 ∧ v = 4) ∨
  (u = 0 ∧ v = 4)

noncomputable def hermitianEntry {V : Type*} (arc : V → V → Prop) (u v : V) : ℂ :=
  letI : Decidable (arc u v) := Classical.propDecidable _
  letI : Decidable (arc v u) := Classical.propDecidable _
  if arc u v then
    if arc v u then 1 else Complex.I
  else if arc v u then -Complex.I else 0

noncomputable def hermitianAdjacency {V : Type*} (arc : V → V → Prop) : Matrix V V ℂ :=
  fun u v => hermitianEntry arc u v

noncomputable def lastRowPolynomial : Polynomial ℂ :=
  Polynomial.X ^ 5 - 5 * Polynomial.X ^ 3 + 5 * Polynomial.X + 2

def claim_1 : Prop :=
  (∀ u : Fin 5, ¬ lastRowArcs u u) ∧
  Matrix.charpoly (hermitianAdjacency lastRowArcs) = lastRowPolynomial ∧
  ∃ v : Fin 5 → ℂ, v ≠ 0 ∧
    (hermitianAdjacency lastRowArcs).mulVec v = (2 : ℂ) • v

end Audit.A2223s1
