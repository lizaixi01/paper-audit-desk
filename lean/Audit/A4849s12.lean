import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4849s12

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
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r s : ℕ),
    G.IsRegularOfDegree r → H.IsRegularOfDegree s →
    ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      let m : ℝ := Fintype.card V
      let n : ℝ := Fintype.card W
      let J := (Gᶜ.sum Hᶜ)ᶜ
      largest (blend J a) = largest !![(r:ℝ)+a*n, (1-a)^2*m*n; 1, (s:ℝ)+a*m]

end Audit.A4849s12
