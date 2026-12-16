import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s8

open SimpleGraph

noncomputable def adjMatrixOf (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  fun i j => if G.Adj i j then 1 else 0

noncomputable def spectralRadius (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  let A := adjMatrixOf V G
  sSup {r : ℝ | ∃ x : V → ℝ, ∑ i, (x i)^2 = 1 ∧ r = ∑ i, ∑ j, A i j * x i * x j}

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let n := Fintype.card V
    let m := G.edgeSet.ncard
    n > 0 →
    spectralRadius V G ≥ 2 * (m : ℝ) / (n : ℝ)

end Audit.A3835s8
