import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3514s2

abbrev RandomGraphEdge (m : ℕ) := {e : Fin m × Fin m // e.1 < e.2}

def randomGraphEdgePresent (m : ℕ) (G : RandomGraphEdge m → Bool)
    (i j : Fin m) : Bool :=
  if h : i < j then G ⟨(i, j), h⟩
  else if h' : j < i then G ⟨(j, i), h'⟩
  else false

def randomGraphEdgeCount (m : ℕ) (G : RandomGraphEdge m → Bool) : ℕ :=
  ((Finset.univ : Finset (RandomGraphEdge m)).filter
    (fun e : RandomGraphEdge m => G e = true)).card

def randomGraphTriangleCount (m : ℕ)
    (G : RandomGraphEdge m → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin m × (Fin m × Fin m))).filter
    (fun t : Fin m × (Fin m × Fin m) =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      randomGraphEdgePresent m G t.1 t.2.1 = true ∧
      randomGraphEdgePresent m G t.1 t.2.2 = true ∧
      randomGraphEdgePresent m G t.2.1 t.2.2 = true)).card

noncomputable def randomGraphTriangleProb (m : ℕ) (p : ℝ) : ℝ :=
  letI := Classical.propDecidable
  (Finset.univ : Finset (RandomGraphEdge m → Bool)).sum
    (fun G =>
      if (randomGraphTriangleCount m G : ℝ) >
          2 * (Nat.choose m 3 : ℝ) * p ^ 3 then
        p ^ randomGraphEdgeCount m G *
          (1 - p) ^ (Nat.choose m 2 - randomGraphEdgeCount m G)
      else 0)

noncomputable def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) (p : ℝ),
      0 < m →
      0 < p →
      p ≤ 1 →
      1 / (m : ℝ) < p →
      2 * (Nat.choose m 3 : ℝ) * p ^ 3 < (Nat.choose m 3 : ℝ) →
      randomGraphTriangleProb m p >
        Real.exp (-(C * (m : ℝ) ^ 3 * p ^ 3))

end Audit.A3514s2
