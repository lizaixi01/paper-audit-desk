import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3776s13

def degOf (V : Type) [Fintype V] [DecidableEq V] (E : Type) [Fintype E]
    (head tail : E → V) (v : V) : ℕ :=
  (Finset.univ.filter (fun e : E => head e = v ∨ tail e = v)).card

noncomputable def pprime (V : Type) [Fintype V] [DecidableEq V] (E : Type) [Fintype E]
    (head tail : E → V) (w c : E → ℝ) (e : E) : ℝ :=
  (1 / 2) * (c e * w e / ∑ e' : E, c e' * w e'
    + 1 / ((Fintype.card V : ℝ) * (Nat.min (degOf V E head tail (head e)) (degOf V E head tail (tail e)) : ℝ)))

def claim_1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Type) [Fintype E]
    (head tail : E → V) (w c : E → ℝ),
  (∀ e : E, 0 < w e) →
  (∀ e : E, 0 ≤ c e) →
  0 < ∑ e : E, c e * w e →
  (∀ v : V, 0 < degOf V E head tail v) →
  (∀ e : E,
    (1 / 2) / ((Fintype.card V : ℝ) * (Nat.min (degOf V E head tail (head e)) (degOf V E head tail (tail e)) : ℝ))
    ≤ pprime V E head tail w c e)

end Audit.A3776s13
