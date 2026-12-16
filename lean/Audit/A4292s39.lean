import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s39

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

def possible (w : WordD d k) (R : Shape k) :=
  ∃ n : ℕ, ∃ (t : Visits k n) (g : SymDraw d n), shape t = R ∧ follows w t g

noncomputable def vertices (R : Shape k) := Nat.card (Set.range R)

noncomputable def edges (w : WordD d k) (R : Shape k) := ∑ j, inputs w R j

noncomputable def orderW (w : WordD d k) (R : Shape k) : ℤ :=
  (edges w R : ℤ) - vertices R

def reduced (w : WordD d k) : Prop :=
  ∀ i j : Fin k, i.val + 1 = j.val → w j ≠ ((w i).1, !(w i).2)

def claim_1 : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → Even d →
    ∀ k : ℕ, 1 ≤ k → ∀ w : WordD d k, reduced w →
    let N := ∑ j ∈ range (r+1), k.choose j * k^j
    Nat.card {R : Shape k // possible w R ∧ orderW w R ≤ (r:ℤ)-1} ≤ N ∧
    (N:ℝ) ≤ C*(k:ℝ)^(2*r)

end Audit.A4292s39
