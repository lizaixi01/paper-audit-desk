import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3036s5

def triangRel {V : Type} (G : SimpleGraph V) (x y : V ⊕ G.edgeSet) : Prop :=
  match x, y with
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inl u, Sum.inr e => u ∈ (e : Sym2 V)
  | Sum.inr e, Sum.inl u => u ∈ (e : Sym2 V)
  | Sum.inr _, Sum.inr _ => False

def triangStep {V : Type} (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) :=
  SimpleGraph.fromRel (triangRel G)

structure FinSimpleGraph where
  V : Type
  adjGraph : SimpleGraph V
  fintypeV : Fintype V

noncomputable def triangFinSimpleGraph (g : FinSimpleGraph) : FinSimpleGraph where
  V := g.V ⊕ g.adjGraph.edgeSet
  adjGraph := triangStep g.adjGraph
  fintypeV :=
    letI := g.fintypeV
    letI : Finite (Sym2 g.V) :=
      Finite.of_surjective (fun p : g.V × g.V => s(p.1, p.2))
        (fun x => Sym2.ind (fun a b => ⟨(a, b), rfl⟩) x)
    Fintype.ofFinite (g.V ⊕ g.adjGraph.edgeSet)

noncomputable def iterTriang {V : Type} [Fintype V] (G : SimpleGraph V) :
    ℕ → FinSimpleGraph
  | 0 => ⟨V, G, inferInstance⟩
  | n + 1 => triangFinSimpleGraph (iterTriang G n)

open Classical in
noncomputable def edgeCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  letI : Finite (Sym2 V) :=
    Finite.of_surjective (fun p : V × V => s(p.1, p.2))
      (fun x => Sym2.ind (fun a b => ⟨(a, b), rfl⟩) x)
  letI : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  Fintype.card G.edgeSet

open Classical in
noncomputable def normLaplacian (g : FinSimpleGraph) : Matrix g.V g.V ℝ :=
  letI := g.fintypeV
  1 - Matrix.of fun i j =>
    if g.adjGraph.Adj i j then
      1 / Real.sqrt
        (((Finset.univ.filter (fun k => g.adjGraph.Adj i k)).card : ℝ) *
         ((Finset.univ.filter (fun k => g.adjGraph.Adj j k)).card : ℝ))
    else 0

open Classical in
noncomputable def kemenyConstant (g : FinSimpleGraph) : ℝ :=
  letI := g.fintypeV
  (((normLaplacian g).charpoly.roots.erase 0).map (fun x => 1 / x)).sum

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
    let N₀ : ℝ := Fintype.card V
    let E₀ : ℝ := edgeCount G
    (∀ n : ℕ, 0 < n →
      kemenyConstant (iterTriang G n) =
        2 * kemenyConstant (iterTriang G (n - 1)) - N₀ / 3 +
          ((5 : ℝ) ^ (n - 1) + 1) / 6 * E₀) ∧
    (∀ n : ℕ,
      kemenyConstant (iterTriang G n) =
        (2 : ℝ) ^ n * kemenyConstant ⟨V, G, inferInstance⟩ +
          (1 - (2 : ℝ) ^ n) / 3 * N₀ +
          (5 * (3 : ℝ) ^ n - (2 : ℝ) ^ (n + 2) - 1) / 6 * E₀)

end Audit.A3036s5
