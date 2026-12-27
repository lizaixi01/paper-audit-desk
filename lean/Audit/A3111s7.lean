import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s7

def Reach {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y : Fin n => G.Adj x y) u v

def ReachIn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n)) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y : Fin n => x ∈ S ∧ y ∈ S ∧ G.Adj x y) u v

def ConnectedOn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n)) : Prop :=
  ∀ u : Fin n, u ∈ S → ∀ v : Fin n, v ∈ S → ReachIn G S u v

noncomputable def vertexCountOn {n : ℕ} (S : Set (Fin n)) : ℕ :=
  Nat.card ({x : Fin n // x ∈ S})

noncomputable def edgeCountOn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n)) : ℕ :=
  Nat.card ({p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2})

noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  edgeCountOn G (Set.univ : Set (Fin n))

def BipartiteOn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n)) : Prop :=
  ∃ color : Fin n → Bool,
    ∀ u : Fin n, u ∈ S → ∀ v : Fin n, v ∈ S → G.Adj u v → color u ≠ color v

def IsTreeOn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n)) : Prop :=
  ConnectedOn G S ∧ edgeCountOn G S + 1 = vertexCountOn S

def IsOddUnicyclicOn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n)) : Prop :=
  ConnectedOn G S ∧ (edgeCountOn G S = vertexCountOn S) ∧ ¬ BipartiteOn G S

def component {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Set (Fin n) :=
  {u : Fin n | Reach G v u}

def IsComponentSet {n : ℕ} (G : SimpleGraph (Fin n)) (S : Set (Fin n)) : Prop :=
  ∃ v : Fin n, S = component G v

def IsTUGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Set (Fin n), IsComponentSet G S → IsTreeOn G S ∨ IsOddUnicyclicOn G S

noncomputable def treeComponentCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card ({S : Set (Fin n) // IsComponentSet G S ∧ IsTreeOn G S})

noncomputable def oddUnicyclicComponentCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card ({S : Set (Fin n) // IsComponentSet G S ∧ IsOddUnicyclicOn G S})

def claim_1 : Prop :=
  ∀ (n k c s : ℕ) (G : SimpleGraph (Fin n)),
    IsTUGraph G →
    edgeCount G + k = n →
    oddUnicyclicComponentCount G = c →
    treeComponentCount G = s →
    s = k

end Audit.A3111s7
