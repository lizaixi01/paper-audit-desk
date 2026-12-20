import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s11

open scoped Classical BigOperators

def independent {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

def regular {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = d

noncomputable def partition {V : Type} [Fintype V] (G : SimpleGraph V) (z : ℝ) : ℝ :=
  ∑ S : Finset V, if independent G S then z ^ S.card else 0

def doubleCover {V : Type} (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj a b := match a,b with
    | Sum.inl v,Sum.inr w => G.Adj v w
    | Sum.inr w,Sum.inl v => G.Adj v w
    | _,_ => False
  symm := by constructor; intro a b; cases a <;> cases b <;> exact id
  loopless := by constructor; intro a; cases a <;> exact id

def completeBipartite (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) where
  Adj a b := match a,b with
    | Sum.inl _,Sum.inr _ => True
    | Sum.inr _,Sum.inl _ => True
    | _,_ => False
  symm := by constructor; intro a b; cases a <;> cases b <;> exact id
  loopless := by constructor; intro a; cases a <;> exact id

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ), 0 < d → regular G d →
    ∀ a : ℝ, 0 ≤ a →
      regular (doubleCover G) d ∧
      partition (doubleCover G) a ≤ partition (completeBipartite d) a ^
        ((Fintype.card V : ℝ) / (d : ℝ))

end Audit.A3613s11
