import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3757s37

noncomputable def indepCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Nat.card {s : Finset V // ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v}

noncomputable def graphDegree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  Nat.card {u : V // G.Adj v u}

noncomputable def isoCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Nat.card {v : V // ∀ u : V, ¬ G.Adj v u}

def completeBipartite (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) :=
  SimpleGraph.fromRel (fun x y =>
    match x, y with
    | Sum.inl _, Sum.inr _ => True
    | _, _ => False)

noncomputable def orientedEdges {V : Type} [Fintype V] (G : SimpleGraph V) : Finset (V × V) :=
  letI : DecidableEq V := Classical.decEq V
  letI : DecidableRel G.Adj := fun u v => Classical.propDecidable (G.Adj u v)
  let e := Fintype.equivFin V
  (Finset.univ : Finset (V × V)).filter
    (fun p : V × V => G.Adj p.1 p.2 ∧ e p.1 < e p.2)

noncomputable def bipartiteFactor (a b : ℕ) : ℝ :=
  Real.rpow (indepCount (completeBipartite a b) : ℝ)
    (1 / ((a * b : ℕ) : ℝ))

noncomputable def j {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (2 : ℝ) ^ isoCount G *
    Finset.prod (orientedEdges G)
      (fun p : V × V =>
        bipartiteFactor (graphDegree G p.1) (graphDegree G p.2))

def doubleCover {V : Type} (G : SimpleGraph V) : SimpleGraph (V × Bool) :=
  SimpleGraph.fromRel
    (fun (x : V × Bool) (y : V × Bool) => x.2 ≠ y.2 ∧ G.Adj x.1 y.1)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    j G ^ (2 : ℕ) = j (doubleCover G)

end Audit.A3757s37
