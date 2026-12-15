import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3382s3

structure BipartiteGraph where
  L : Finset Nat
  R : Finset Nat
  E : Finset (Nat × Nat)
  left_right : Disjoint L R
  edge_mem : ∀ p ∈ E, p.1 ∈ L ∧ p.2 ∈ R

def BipartiteGraph.V (G : BipartiteGraph) : Finset Nat :=
  G.L ∪ G.R

def BipartiteGraph.Edge (G : BipartiteGraph) (u v : Nat) : Prop :=
  (u, v) ∈ G.E ∨ (v, u) ∈ G.E

def BipartiteGraph.Opposite (G : BipartiteGraph) (u v : Nat) : Prop :=
  (u ∈ G.L ∧ v ∈ G.R) ∨ (v ∈ G.L ∧ u ∈ G.R)

noncomputable def BipartiteGraph.Neighbors (G : BipartiteGraph) (u : Nat)
    (S : Finset Nat) : Finset Nat :=
  @Finset.filter Nat (fun v => G.Edge u v) (fun v => Classical.propDecidable _) S

noncomputable def BipartiteGraph.AntiNeighbors (G : BipartiteGraph) (u : Nat)
    (S : Finset Nat) : Finset Nat :=
  @Finset.filter Nat (fun v => G.Opposite u v ∧ ¬ G.Edge u v) (fun v => Classical.propDecidable _) S

noncomputable def BipartiteGraph.CommonNeighbors (G : BipartiteGraph)
    (P_R C_L : Finset Nat) : Finset Nat :=
  @Finset.filter Nat (fun w => ∀ v ∈ P_R, G.Edge v w) (fun w => Classical.propDecidable _) C_L

def BipartiteGraph.BLeft (G : BipartiteGraph) (B : Finset Nat) : Finset Nat :=
  B.filter fun v => v ∈ G.L

def BipartiteGraph.BRight (G : BipartiteGraph) (B : Finset Nat) : Finset Nat :=
  B.filter fun v => v ∈ G.R

noncomputable def BipartiteGraph.IsInducedSBiplex (G : BipartiteGraph) (s : Int)
    (B : Finset Nat) : Prop :=
  (∀ u ∈ G.BLeft B,
    ((G.BRight B).card : Int) - ((G.Neighbors u (G.BRight B)).card : Int) ≤ s) ∧
  (∀ v ∈ G.BRight B,
    ((G.BLeft B).card : Int) - ((G.Neighbors v (G.BLeft B)).card : Int) ≤ s)

def claim_1 : Prop :=
  ∀ (G : BipartiteGraph) (s : Int) (s_pos : 0 < s)
    (ub_L ub_R : Nat)
    (P P_L P_R C_L C_R : Finset Nat),
    P = P_L ∪ P_R →
    P_L ⊆ G.L →
    P_R ⊆ G.R →
    C_L ⊆ G.L →
    C_R ⊆ G.R →
    P ⊆ G.V →
    ((P_R.card = ub_R ∨ C_R = ∅) →
      ∀ B : Finset Nat,
        B ⊆ G.V →
        P ⊆ B →
        B ⊆ P ∪ C_L ∪ C_R →
        G.IsInducedSBiplex s B →
          ((G.BLeft B).card : Int) ≤
            (P_L.card : Int) +
            ((G.CommonNeighbors P_R C_L).card : Int) +
            ∑ u ∈ P_R,
              min (s - ((G.AntiNeighbors u P_L).card : Int))
                ((G.AntiNeighbors u C_L).card : Int)) ∧
    ((P_L.card = ub_L ∨ C_L = ∅) →
      ∀ B : Finset Nat,
        B ⊆ G.V →
        P ⊆ B →
        B ⊆ P ∪ C_L ∪ C_R →
        G.IsInducedSBiplex s B →
          ((G.BRight B).card : Int) ≤
            (P_R.card : Int) +
            ((G.CommonNeighbors P_L C_R).card : Int) +
            ∑ u ∈ G.L,
              min (s - ((G.AntiNeighbors u P_R).card : Int))
                ((G.AntiNeighbors u C_R).card : Int))

end Audit.A3382s3
