import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3701s75

noncomputable def coloringCount (V : Type) [Fintype V]
    (G : SimpleGraph V) (q : ℕ) : ℕ :=
  Nat.card {f : V → Fin q // ∀ (u v : V), G.Adj u v → f u ≠ f v}

noncomputable def completeBipartiteColoringCount (q a b : ℕ) : ℕ :=
  Nat.card {f : (Fin a ⊕ Fin b) → Fin q //
    ∀ (i : Fin a) (j : Fin b), f (Sum.inl i) ≠ f (Sum.inr j)}

noncomputable def vertexDegree (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (Finset.univ.filter (fun w : V => G.Adj v w)).card

noncomputable def edgeColorFactor (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (s : Sym2 V) : ℝ :=
  let p : V × V := s.out
  Real.rpow
    ((completeBipartiteColoringCount q
      (vertexDegree V G (p.1))
      (vertexDegree V G (p.2)) : ℕ) : ℝ)
    ((1 : ℝ) / ((vertexDegree V G (p.1) : ℝ) *
      (vertexDegree V G (p.2) : ℝ)))

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ), 3 ≤ q → (∀ v : V, 0 < vertexDegree V G v) →
      ((coloringCount V G q : ℕ) : ℝ) ≤
        G.edgeFinset.prod (fun s : Sym2 V => edgeColorFactor V G q s)

end Audit.A3701s75
