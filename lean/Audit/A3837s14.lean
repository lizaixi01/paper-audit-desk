import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3837s14

noncomputable def indPolyOn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (lam : ℝ) : ℝ :=
  ∑ I ∈ S.powerset.filter (fun I : Finset V => ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v), lam ^ I.card

noncomputable def remainingVerts {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) : Finset V :=
  Finset.univ.filter (fun v => v ≠ w ∧ ¬ G.Adj w v)

noncomputable def distSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => G.dist w v = k)

noncomputable def distGeSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => k ≤ G.dist w v)

noncomputable def eFun {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w v : V) : ℕ :=
  ((Finset.univ.filter (fun u => G.Adj v u)).filter (fun u => G.dist w u = 1)).card

noncomputable def fFun {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w v : V) : ℕ :=
  ((Finset.univ.filter (fun u => G.Adj v u)).filter (fun u => ¬ G.dist w u = 1)).card

noncomputable def Pdel {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (lam : ℝ) : ℝ :=
  indPolyOn G (remainingVerts G w) lam

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (lam : ℝ) (Δ : ℕ),
    lam > 0 →
    (∀ v : V, G.degree v ≤ Δ) →
    G.degree w = Δ →
    G.Preconnected →
    (Finset.univ : Finset V) = distGeSet G w 0 →
    (∀ v : V, G.dist w v = 0 ↔ v = w) →
    (∀ v : V, G.dist w v = 1 ↔ G.Adj w v) →
    (∀ u ∈ distSet G w 2, eFun G w u + fFun G w u = G.degree u) →
    lam * Pdel G w lam =
      lam *
        ((∏ v ∈ distSet G w 2, (((fFun G w v : ℝ) + 1) * lam + 1) ^ (1 / ((fFun G w v : ℝ) + 1))) *
          (∏ v ∈ distGeSet G w 3, (((G.degree v : ℝ) + 1) * lam + 1) ^ (1 / ((G.degree v : ℝ) + 1))))

end Audit.A3837s14
