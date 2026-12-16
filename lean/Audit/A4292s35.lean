import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s35

open Finset Filter
open scoped Classical Topology

abbrev SymDraw (d n : ℕ) := Fin (d/2) → Equiv.Perm (Fin n)
abbrev WordD (d k : ℕ) := Fin k → Fin (d/2) × Bool
abbrev Visits (k n : ℕ) := Fin (k+1) → Fin n
abbrev Shape (k : ℕ) := Fin (k+1) → Fin (k+1) → Prop

variable {d k n : ℕ}

def shape (t : Visits k n) : Shape k := fun i j => t i = t j

def entry (w : WordD d k) (i : Fin k) := if (w i).2 then i.castSucc else i.succ
def exitPos (w : WordD d k) (i : Fin k) := if (w i).2 then i.succ else i.castSucc

def follows (w : WordD d k) (t : Visits k n) (g : SymDraw d n) : Prop :=
  ∀ i, g (w i).1 (t (entry w i)) = t (exitPos w i)

noncomputable def chance (w : WordD d k) (t : Visits k n) : ℝ :=
  ((univ.filter (follows w t)).card : ℝ) / Fintype.card (SymDraw d n)

noncomputable def inputs (w : WordD d k) (R : Shape k) (j : Fin (d/2)) : ℕ :=
  Nat.card ((fun i => R (entry w i)) '' {i | (w i).1 = j})

def claim_1 : Prop :=
  ∀ d : ℕ, 0 < d → Even d → ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
    ∀ (w : WordD d k) (t : Visits k n), (∃ g, follows w t g) → ∀ j : Fin (d/2),
    let a := inputs w (shape t) j
    chance w t = (∏ _i : Fin (d/2), 1 / (n.descFactorial a : ℝ)) ∧
    (∏ _i : Fin (d/2), 1 / (n.descFactorial a : ℝ)) =
      ∏ _i : Fin (d/2), ((n-a).factorial : ℝ) / (n.factorial : ℝ)

end Audit.A4292s35
