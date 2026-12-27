import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s4

def IsSigning {V : Type*} (G : SimpleGraph V) (sgn : V → V → ℝ) : Prop :=
  (∀ u v : V, G.Adj u v → sgn u v = sgn v u) ∧
  (∀ u v : V, G.Adj u v → sgn u v = (1 : ℝ) ∨ sgn u v = (-1 : ℝ))

def negSign {V : Type*} (sgn : V → V → ℝ) : V → V → ℝ :=
  fun u v => -sgn u v

def Reachable {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y : V => G.Adj x y) u v

def Component {V : Type*} (G : SimpleGraph V) (u : V) : Set V :=
  {v : V | Reachable G u v}

def IsBalancedOn {V : Type*} (G : SimpleGraph V) (sgn : V → V → ℝ) (S : Set V) : Prop :=
  ∃ tau : V → ℝ,
    (∀ v : V, v ∈ S → tau v = (1 : ℝ) ∨ tau v = (-1 : ℝ)) ∧
    (∀ u v : V, u ∈ S → v ∈ S → G.Adj u v → sgn u v = tau u * tau v)

noncomputable def balancedComponents {V : Type*} (G : SimpleGraph V) (sgn : V → V → ℝ) : ℕ :=
  Nat.card { S : Set V // (∃ u : V, S = Component G u) ∧ IsBalancedOn G sgn S }

noncomputable def vertexDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  Finset.card (Finset.univ.filter (fun w : V => G.Adj v w))

noncomputable def adjacencyMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (sgn : V → V → ℝ) : Matrix V V ℝ :=
  fun u v => if G.Adj u v then sgn u v else (0 : ℝ)

noncomputable def laplacianMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (sgn : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun v : V => (vertexDegree G v : ℝ)) - adjacencyMatrix G sgn

noncomputable def averageDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (Finset.sum Finset.univ (fun v : V => (vertexDegree G v : ℝ))) /
    (Fintype.card V : ℝ)

noncomputable def adjacencyEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (sgn : V → V → ℝ) : ℝ :=
  ((Matrix.charpoly (adjacencyMatrix G sgn)).roots.map (fun x : ℝ => |x|)).sum

noncomputable def laplacianEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (sgn : V → V → ℝ) : ℝ :=
  (((Matrix.charpoly (laplacianMatrix G sgn)).roots).map
    (fun x : ℝ => |x - averageDegree G|)).sum

noncomputable def IsEigenListing {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (lam : Fin (Fintype.card V) → ℝ) : Prop :=
  (Finset.univ : Finset (Fin (Fintype.card V))).val.map lam = (Matrix.charpoly A).roots

noncomputable def IsAdjEigenListing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (sgn : V → V → ℝ)
    (lam : Fin (Fintype.card V) → ℝ) : Prop :=
  Monotone lam ∧ IsEigenListing (adjacencyMatrix G sgn) lam

noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (sgn : V → V → ℝ) (k : ℕ),
    IsSigning G sgn →
    (∀ v : V, vertexDegree G v = k) →
    ∀ lam : Fin (Fintype.card V) → ℝ,
      IsAdjEigenListing G sgn lam →
      let bneg : ℕ := balancedComponents G (negSign sgn);
      let bpos : ℕ := balancedComponents G sgn;
      (∀ i : Fin (Fintype.card V), i.val < bneg → lam i = -(k : ℝ)) ∧
      (∀ i : Fin (Fintype.card V), bneg ≤ i.val → i.val < Fintype.card V - bpos →
        -(k : ℝ) < lam i ∧ lam i < (k : ℝ)) ∧
      (∀ i : Fin (Fintype.card V), Fintype.card V - bpos ≤ i.val → lam i = (k : ℝ)) ∧
      IsEigenListing (laplacianMatrix G sgn)
        (fun i : Fin (Fintype.card V) => (k : ℝ) - lam i) ∧
      (∀ i : Fin (Fintype.card V), i.val < bneg → (k : ℝ) - lam i = 2 * (k : ℝ)) ∧
      (∀ i : Fin (Fintype.card V), bneg ≤ i.val → i.val < Fintype.card V - bpos →
        0 < (k : ℝ) - lam i ∧ (k : ℝ) - lam i < 2 * (k : ℝ)) ∧
      (∀ i : Fin (Fintype.card V), Fintype.card V - bpos ≤ i.val →
        (k : ℝ) - lam i = 0) ∧
      laplacianEnergy G sgn = adjacencyEnergy G sgn

end Audit.A3636s4
