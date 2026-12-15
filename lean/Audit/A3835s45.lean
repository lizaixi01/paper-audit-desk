import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s45

noncomputable def AdjacencyMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  fun i j => if G.Adj i j then 1 else 0

def EigenEquation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (x : V → ℝ) : Prop :=
  ∀ i, r * x i = ∑ j, AdjacencyMatrix G i j * x j

noncomputable def SpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup {r : ℝ | ∃ x : V → ℝ, (∃ i, x i ≠ 0) ∧ EigenEquation G r x}

noncomputable def MaximumDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (fun i => (G.neighborFinset i).card)

noncomputable def EqualityBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k l : ℕ) : ℝ :=
  min (MaximumDegree G : ℝ)
    (((k : ℝ) - (l : ℝ) + 1 +
      Real.sqrt (((k : ℝ) - (l : ℝ) + 1) ^ 2 +
        4 * (l : ℝ) * ((Fintype.card V : ℝ) - 1))) / 2)

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k l : ℕ),
    k ≤ l →
    SpectralRadius G = EqualityBound G k l →
    G.Connected →
    ∃ x : V → ℝ,
      (∀ i, 0 < x i) ∧ EigenEquation G (SpectralRadius G) x

end Audit.A3835s45
