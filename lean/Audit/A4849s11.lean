import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4849s11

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
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (a : ℝ), 0 ≤ a → a < 1 →
    let M := blend G a
    let r := largest M
    ∀ x, vectorFor M r x → (∀ j, 0 ≤ x j) →
    (G.Connected → (∀ j, 0 < x j) ∧
      ∀ y, vectorFor M r y → ∃ c : ℝ, y = c • x) ∧
    (¬G.Connected → ∀ C : G.ConnectedComponent, (∃ i : C, 0 < x i.val) →
      (∀ i : C, 0 < x i.val) ∧ largest (blend C.toSimpleGraph a) = r) ∧
    (G.Connected → ∀ t y, vectorFor M t y → (∀ j, 0 ≤ y j) → t = r) ∧
    (G.Connected → ∀ H : G.Subgraph, H < ⊤ → H.verts.Nonempty →
      largest (blend H.coe a) < r)

end Audit.A4849s11
