import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s3

open SimpleGraph

noncomputable def indepSets (V : Type*) (G : SimpleGraph V) : Set (Set V) :=
  {I | ∀ v ∈ I, ∀ w ∈ I, ¬G.Adj v w}

noncomputable def indepFrom (V : Type*) (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b

noncomputable def bipDouble (V : Type*) (G : SimpleGraph V) : SimpleGraph (V × Fin 2) :=
  SimpleGraph.fromRel (fun x y => (x.2 = 0 ∧ y.2 = 1 ∧ G.Adj x.1 y.1))

noncomputable def isReg (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v : V, Nat.card {w : V // G.Adj v w} = d

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ),
    Nonempty (({I : Set (V × Fin 2) // I ∈ indepSets (V × Fin 2) (bipDouble V G)}) ≃
      ({p : Set V × Set V // indepFrom V G p.1 p.2})) ∧
    (isReg V G d → isReg (V × Fin 2) (bipDouble V G) d)

end Audit.A3613s3
