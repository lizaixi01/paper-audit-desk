import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s28

open scoped Classical BigOperators

def independent {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

def regular {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = d

def bipartite {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ color : V → Bool, ∀ v w, G.Adj v w → color v ≠ color w

def copies {V : Type} (G : SimpleGraph V) (t : ℕ) : SimpleGraph (Fin t × V) where
  Adj a b := a.1 = b.1 ∧ G.Adj a.2 b.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

def completeBipartite (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) where
  Adj a b := match a,b with
    | Sum.inl _,Sum.inr _ => True
    | Sum.inr _,Sum.inl _ => True
    | _,_ => False
  symm := by constructor; intro a b; cases a <;> cases b <;> exact id
  loopless := by constructor; intro a; cases a <;> exact id

noncomputable def independentCount {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun S : Finset V => S.card = k ∧ independent G S).card

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ), 0 < d → regular G d →
    bipartite G → ∀ k : ℕ,
      independentCount (copies G d) k ≤
        independentCount (copies (completeBipartite d) (Fintype.card V / 2)) k

end Audit.A3613s28
