import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4849s13

open Finset
open scoped Classical

variable {V : Type} [Fintype V]

noncomputable def deg (G : SimpleGraph V) (u : V) : ℝ := G.degree u

noncomputable def blend (G : SimpleGraph V) (a : ℝ) : Matrix V V ℝ :=
  a • Matrix.diagonal (deg G) + (1-a) • G.adjMatrix ℝ

def vectorFor (M : Matrix V V ℝ) (t : ℝ) (x : V → ℝ) : Prop :=
  x ≠ 0 ∧ M.mulVec x = t • x

noncomputable def largest (M : Matrix V V ℝ) : ℝ := sSup {t | ∃ x, vectorFor M t x}

def unitLen (x : V → ℝ) : Prop := ∑ i, (x i)^2 = 1

noncomputable def quadratic (M : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  ∑ i, M.mulVec x i * x i

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (a : ℝ), 0 ≤ a → a < 1 →
  ∀ u v w : V, G.Adj u v → u ≠ w → ¬G.Adj u w →
    let H := G.deleteEdges {s(u,v)} ⊔ SimpleGraph.edge u w
    ∀ x, unitLen x → vectorFor (blend G a) (largest (blend G a)) x → 0 < x u →
      quadratic (blend G a) x ≤ quadratic (blend H a) x →
      largest (blend G a) < largest (blend H a)

end Audit.A4849s13
