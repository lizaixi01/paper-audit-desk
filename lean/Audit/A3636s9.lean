import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s9

structure PaperSignedGraph where
  V : Type
  finiteV : Fintype V
  adj : V → V → Prop
  adj_symm : ∀ u v : V, adj u v → adj v u
  adj_irrefl : ∀ u : V, ¬ adj u u
  sign : ∀ (u v : V), adj u v → Int
  sign_symm : ∀ (u v : V) (h : adj u v), sign u v h = sign v u (adj_symm u v h)
  sign_values : ∀ (u v : V) (h : adj u v), sign u v h = 1 ∨ sign u v h = -1

def BetaVec (nu : Nat) : Type :=
  {b : Fin nu → Int // ∀ i : Fin nu, b i = 0 ∨ b i = 1}

def NepsEdge (nu : Nat) (sg : Fin nu → PaperSignedGraph) (b : BetaVec nu)
    (u v : (i : Fin nu) → (sg i).V) : Prop :=
  u ≠ v ∧ ∀ i : Fin nu,
    (b.val i = 0 ∧ u i = v i) ∨ (b.val i = 1 ∧ (sg i).adj (u i) (v i))

def claim_1 : Prop :=
  ∀ (nu : Nat) (sg : Fin nu → PaperSignedGraph) (b b' : BetaVec nu),
    b ≠ b' →
      ∀ (u v : (i : Fin nu) → (sg i).V),
        ¬ (NepsEdge nu sg b u v ∧ NepsEdge nu sg b' u v)

end Audit.A3636s9
