import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s7

structure LoopGraph (V : Type*) where
  Adj : V → V → Prop
  symm : ∀ u v, Adj u v → Adj v u

def HomSet {V : Type*} {W : Type*} (G : SimpleGraph V) (H : LoopGraph W) : Set (V → W) :=
  {f | ∀ u v, G.Adj u v → H.Adj (f u) (f v)}

def Kdd (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  SimpleGraph.fromRel (fun v w => ∃ a b : Fin d, v = Sum.inl a ∧ w = Sum.inr b)

def claim_1 : Prop :=
  ∀ (V : Type*) (W : Type*) [Fintype V] [DecidableEq V] [Fintype W] (d N : ℕ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : LoopGraph W),
    G.IsBipartite →
    (∀ v, G.degree v = d) →
    Fintype.card V = N →
    (Set.ncard (HomSet G H) : ℝ) ≤
      (Set.ncard (HomSet (Kdd d) H) : ℝ) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s7
