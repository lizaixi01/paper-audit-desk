import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1749

def attachedAdj {n p : Nat} (g : SimpleGraph (Fin n)) [DecidableRel g.Adj]
    (root : Fin n) (two : Bool) (i j : Fin (n+p)) : Bool :=
  if hi : i.val < n then
    if hj : j.val < n then decide (g.Adj ⟨i.val,hi⟩ ⟨j.val,hj⟩)
    else decide (i.val = root.val ∧ (j.val = n ∨ (two = true ∧ j.val = n+2)))
  else if j.val < n then
    decide (j.val = root.val ∧ (i.val = n ∨ (two = true ∧ i.val = n+2)))
  else
    decide ((i.val+1 = j.val ∧ (two = false ∨ j.val ≠ n+2)) ∨
      (j.val+1 = i.val ∧ (two = false ∨ i.val ≠ n+2)))

def adjDegree {n : Nat} (adj : Fin n → Fin n → Bool) (i : Fin n) : Nat :=
  ((List.finRange n).filter (adj i)).length

noncomputable def alphaMatrix {n : Nat} (adj : Fin n → Fin n → Bool) (alpha : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if i = j then alpha * (adjDegree adj i : ℝ) else 0) +
    (if adj i j then 1-alpha else 0)

noncomputable def alphaChar {n : Nat} (adj : Fin n → Fin n → Bool) (alpha lambda : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  lambda • 1 - alphaMatrix adj alpha

noncomputable def alphaRadius {n : Nat} (adj : Fin n → Fin n → Bool) (alpha : ℝ) : ℝ :=
  sSup {lambda | (alphaChar adj alpha lambda).det = 0}

def claim_1 : Prop :=
  ∀ (n p : Nat) (g : SimpleGraph (Fin n)) [DecidableRel g.Adj] (root : Fin n) (alpha : ℝ),
    g.IsTree → 4 ≤ p → 0 ≤ alpha → alpha < 1 →
    alphaRadius (attachedAdj (p := p) g root false) alpha <
      alphaRadius (attachedAdj (p := p) g root true) alpha

end Audit.A1749
