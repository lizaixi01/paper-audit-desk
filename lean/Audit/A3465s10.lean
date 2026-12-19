import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3465s10

def HasCycleOfLength {V : Type} (G : SimpleGraph V) (m : ℕ) : Prop :=
  3 ≤ m ∧ ∃ f : ZMod m → V, Function.Injective f ∧
    ∀ i : ZMod m, G.Adj (f i) (f (i + 1))

noncomputable def circumference {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.range (Fintype.card V + 1)).sup
    (fun m => if HasCycleOfLength G m then m else 0)

def IsConnected {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ x y : V, Relation.ReflTransGen (fun a b => G.Adj a b) x y

def ConnectedAfterDelete {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ x y : {z : V // z ≠ v},
    Relation.ReflTransGen
      (fun (a b : {z : V // z ≠ v}) => G.Adj a.1 b.1) x y

def IsTwoConnected {V : Type} (G : SimpleGraph V) : Prop :=
  IsConnected G ∧ ∀ v : V, ConnectedAfterDelete G v

noncomputable def vertexDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact ((Finset.univ : Finset V).filter (fun x => G.Adj v x)).card

noncomputable def minimumDegree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  Fintype.card V -
    (Finset.univ : Finset V).sup
      (fun v => Fintype.card V - vertexDegree G v)

noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n δ : ℕ),
      Fintype.card V = n →
      δ = minimumDegree G →
      IsTwoConnected G →
      circumference G ≥ min (2 * δ) n

end Audit.A3465s10
