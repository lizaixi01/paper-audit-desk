import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s16

noncomputable def relEntropy {X : Type*} [Fintype X] (μ ν : X → ℝ) : ℝ :=
  ∑ x : X, μ x * (Real.log (μ x) - Real.log (ν x))

noncomputable def vertexDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℝ :=
  (G.degree v : ℝ) / (2 * (G.edgeFinset.card : ℝ))

def isForest {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) : Prop :=
  H.IsAcyclic

def edgeMarginalEq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : Type*} [Fintype W] [DecidableEq W]
    (μ : (W → V) → ℝ) (a b : W) : Prop :=
  ∀ x y : V,
    (∑ f : W → V, if f a = x ∧ f b = y then μ f else 0) =
      (if G.Adj x y then (1 : ℝ) / (2 * (G.edgeFinset.card : ℝ)) else 0)

def vertexMarginalEq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : Type*} [Fintype W] [DecidableEq W]
    (μ : (W → V) → ℝ) (a : W) : Prop :=
  ∀ x : V, (∑ f : W → V, if f a = x then μ f else 0) = vertexDist G x

def claim_1 : Prop :=
  ∀ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
    (H : SimpleGraph V) (_ : DecidableRel H.Adj) (_ : isForest H)
    (Hpos : 0 < H.edgeFinset.card)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : 0 < G.edgeFinset.card)
    (μ : (V → V) → ℝ)
    (_ : ∀ f, 0 ≤ μ f)
    (_ : ∑ f : V → V, μ f = 1)
    (_ : ∀ f, μ f ≠ 0 → ∀ a b : V, H.Adj a b → G.Adj (f a) (f b))
    (_ : ∀ a b : V, H.Adj a b → edgeMarginalEq G μ a b)
    (_ : ∀ a : V, vertexMarginalEq G μ a),
    relEntropy μ (fun _ : V → V => (1 : ℝ) / ((Fintype.card V : ℝ) ^ (Fintype.card V))) ≥
      relEntropy (fun p : V × V => if G.Adj p.1 p.2 then (1 : ℝ) / (2 * (G.edgeFinset.card : ℝ)) else 0)
        (fun _ : V × V => (1 : ℝ) / ((Fintype.card V : ℝ) ^ 2)) * (H.edgeFinset.card : ℝ)
        - relEntropy (vertexDist G) (fun _ : V => (1 : ℝ) / (Fintype.card V : ℝ))
          * ((2 * (H.edgeFinset.card : ℝ)) - (Fintype.card V : ℝ))

end Audit.A3076s16
