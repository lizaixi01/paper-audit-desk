import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4849s18

open Finset
open scoped Classical

variable {V : Type} [Fintype V]

noncomputable def deg (G : SimpleGraph V) (u : V) : ℝ := G.degree u

noncomputable def blend (G : SimpleGraph V) (a : ℝ) : Matrix V V ℝ :=
  a • Matrix.diagonal (deg G) + (1-a) • G.adjMatrix ℝ

def vectorFor (M : Matrix V V ℝ) (t : ℝ) (x : V → ℝ) : Prop :=
  x ≠ 0 ∧ M.mulVec x = t • x

noncomputable def largest (M : Matrix V V ℝ) : ℝ := sSup {t | ∃ x, vectorFor M t x}

noncomputable def walks (G : SimpleGraph V) (u : V) : ℝ :=
  ∑ v ∈ G.neighborFinset u, deg G v

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), (∀ i, 0 < deg G i) →
    ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    let r := largest (blend G a)
    let S := Set.range (fun i => a*deg G i + (1-a)/deg G i * walks G i)
    let reg := ∃ d, G.IsRegularOfDegree d
    r ≤ sSup S ∧ sInf S ≤ r ∧
    (1/2 < a → a < 1 → G.Connected →
      (r = sSup S ↔ reg) ∧ (r = sInf S ↔ reg))

end Audit.A4849s18
