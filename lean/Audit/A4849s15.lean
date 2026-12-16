import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4849s15

open Finset
open scoped Classical

variable {V : Type} [Fintype V]

noncomputable def deg (G : SimpleGraph V) (u : V) : ℝ := G.degree u

noncomputable def blend (G : SimpleGraph V) (a : ℝ) : Matrix V V ℝ :=
  a • Matrix.diagonal (deg G) + (1-a) • G.adjMatrix ℝ

def vectorFor (M : Matrix V V ℝ) (t : ℝ) (x : V → ℝ) : Prop :=
  x ≠ 0 ∧ M.mulVec x = t • x

noncomputable def largest (M : Matrix V V ℝ) : ℝ := sSup {t | ∃ x, vectorFor M t x}

def related (G : SimpleGraph V) (u v : V) : Prop := ∃ p : G.Iso G, p u = v

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), G.Connected →
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
  ∀ x, vectorFor (blend G a) (largest (blend G a)) x →
  ∀ u, ∃ c : ℝ, ∀ v, related G u v → x v = c

end Audit.A4849s15
