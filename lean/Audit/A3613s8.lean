import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s8

def indepSets {V : Type*} (G : SimpleGraph V) : Set (Set V) :=
  {I | ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v}

def homSet {V W : Type*} (G : SimpleGraph V) (adjH : W → W → Prop) : Set (V → W) :=
  {f | ∀ u v, G.Adj u v → adjH (f u) (f v)}

def k2LoopAdj (a b : Bool) : Prop := a ≠ b ∨ (a = false ∧ b = false)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Set.BijOn (fun f : V → Bool => f ⁻¹' {true}) (homSet G k2LoopAdj) (indepSets G)

end Audit.A3613s8
