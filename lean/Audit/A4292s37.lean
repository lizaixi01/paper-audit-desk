import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s37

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

noncomputable def symChance (w : WordD d k) (R : Shape k) (m : ℕ) : ℝ :=
  ∑ t : Visits k m with shape t = R, chance w t

abbrev PolySeq (d : ℕ) := ℕ → MvPolynomial (Option (Fin (d/2))) ℝ

noncomputable def atInputs (p : PolySeq d) (i : ℕ) (w : WordD d k) (R : Shape k) : ℝ :=
  MvPolynomial.eval (fun v => match v with
    | none => (vertices R : ℝ)
    | some j => inputs w R j) (p i)

def expands (p : PolySeq d) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ (w : WordD d m) (R : Shape m), possible w R →
    ∀ᶠ n : ℕ in atTop, HasSum (fun i => atInputs p i w R / (n:ℝ)^i)
      (symChance w R n * (n:ℝ)^(orderW w R))

def claim_1 : Prop :=
  ∀ d : ℕ, 0 < d → Even d → ∀ p : PolySeq d, expands p → ∀ k n : ℕ, 1 ≤ k → 1 ≤ n → k ≠ n →
    ∀ (w : WordD d k) (t : Visits k n), (∃ g, follows w t g) → ∀ q : ℕ,
    let R := shape t
    ∃ err : ℝ, symChance w R n = (n:ℝ)^(-orderW w R) *
      ((∑ i ∈ range (q+1), atInputs p i w R / (n:ℝ)^i) + err / (n:ℝ)^(q+1)) ∧
      |err| ≤ Real.exp (((q:ℝ)+1)*k/((n:ℝ)-k)) * (k:ℝ)^(2*q+2)

end Audit.A4292s37
