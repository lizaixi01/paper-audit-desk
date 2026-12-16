import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s17

noncomputable def signlessLap (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v => (G.degree v : ℝ)) + G.adjMatrix ℝ

noncomputable def deletePrincipal (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  Matrix.det (M.submatrix (fun j : {x : Fin n // x ≠ i} => j.val)
    (fun j : {x : Fin n // x ≠ i} => j.val))

def isCycleWalk {V : Type*} (G : SimpleGraph V) {v : V} (p : G.Walk v v) : Prop :=
  p.IsTrail ∧ 3 ≤ p.length

def isTreeSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : G.Subgraph) : Prop :=
  H.IsSpanning ∧ H.Connected ∧
    (∀ (v : H.verts) (p : H.coe.Walk v v), ¬ isCycleWalk H.coe p)

noncomputable def numSpanningTrees (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  Nat.card {H : G.Subgraph // isTreeSubgraph G H}

def isOddCycleGraph (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (v : Fin n) (p : G.Walk v v), isCycleWalk G p ∧ Odd p.length ∧
    (∀ w : Fin n, w ∈ p.support) ∧
    (∀ a b : Fin n, G.Adj a b →
      ∃ k : ℕ, ∃ hk : k + 1 < p.support.length,
        (p.support.get ⟨k, by omega⟩ = a ∧ p.support.get ⟨k + 1, hk⟩ = b) ∨
        (p.support.get ⟨k, by omega⟩ = b ∧ p.support.get ⟨k + 1, hk⟩ = a))

def claim_1 : Prop :=
  ∀ (n : ℕ) (_hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (_hconn : G.Connected) (lam : Fin n → ℝ)
    (_hsorted : Monotone lam)
    (_heig : (signlessLap n G).charpoly = ∏ k : Fin n, (Polynomial.X - Polynomial.C (lam k))),
    (∀ i : Fin n,
      ((numSpanningTrees n G : ℝ) ≤ deletePrincipal n (signlessLap n G) i) ∧
      (deletePrincipal n (signlessLap n G) i = (numSpanningTrees n G : ℝ) ↔
        ∀ (v : Fin n) (p : G.Walk v v), isCycleWalk G p → Odd p.length → i ∈ p.support)) ∧
    (((1 : ℝ) / (n : ℝ)) *
        (∑ f : {f : Fin n → Fin n // StrictMono f},
          ∏ j : Fin (n - 1), lam (f.val (Fin.castLE (Nat.sub_le n 1) j))) =
      ((1 : ℝ) / (n : ℝ)) * (∑ i : Fin n, deletePrincipal n (signlessLap n G) i)) ∧
    ((numSpanningTrees n G : ℝ) ≤
      ((1 : ℝ) / (n : ℝ)) * (∑ i : Fin n, deletePrincipal n (signlessLap n G) i)) ∧
    ((((1 : ℝ) / (n : ℝ)) * (∑ i : Fin n, deletePrincipal n (signlessLap n G) i) =
        (numSpanningTrees n G : ℝ)) ↔
      (isOddCycleGraph n G ∨ G.IsBipartite))

end Audit.A3111s17
