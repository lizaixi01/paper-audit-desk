import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3374s66

structure PaperSignedGraph (V : Type*) where
  graph : SimpleGraph V
  sign : Matrix V V ℝ
  sign_symm : ∀ i j : V, sign i j = sign j i
  sign_adj : ∀ {i j : V}, graph.Adj i j → sign i j = (1 : ℝ) ∨ sign i j = -1
  sign_nonadj : ∀ {i j : V}, ¬ graph.Adj i j → sign i j = 0

def paperSignedAdj {V : Type*} (S : PaperSignedGraph V) : Matrix V V ℝ :=
  S.sign

def paperUnsignedAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℝ :=
  fun i j => if G.Adj i j then (1 : ℝ) else 0

def paperSameEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (M N : Matrix V V ℝ) : Prop :=
  M.charpoly = N.charpoly

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (S : PaperSignedGraph V)
    [DecidableRel S.graph.Adj],
    S.graph.IsTree →
      paperSameEigenvalues (paperSignedAdj S) (paperUnsignedAdj S.graph)

end Audit.A3374s66
