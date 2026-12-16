import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4849s16

open Finset
open scoped Classical

variable {V : Type} [Fintype V]

noncomputable def deg (G : SimpleGraph V) (u : V) : ℝ := G.degree u

noncomputable def blend (G : SimpleGraph V) (a : ℝ) : Matrix V V ℝ :=
  a • Matrix.diagonal (deg G) + (1-a) • G.adjMatrix ℝ

def vectorFor (M : Matrix V V ℝ) (t : ℝ) (x : V → ℝ) : Prop :=
  x ≠ 0 ∧ M.mulVec x = t • x

noncomputable def largest (M : Matrix V V ℝ) : ℝ := sSup {t | ∃ x, vectorFor M t x}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (a : ℝ), 0 ≤ a → a ≤ 1 →
    let D : ℝ := G.maxDegree
    let r := largest (G.adjMatrix ℝ)
    let s := largest (blend G a)
    let hasReg := fun d : ℝ => ∃ C : G.ConnectedComponent, ∀ v : C, deg C.toSimpleGraph v = d
    r ≤ s ∧ s ≤ a*D+(1-a)*r ∧
    (s = r → hasReg r) ∧ (s = a*D+(1-a)*r ↔ hasReg D)

end Audit.A4849s16
