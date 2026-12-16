import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4292s44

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

def reduced (w : WordD d k) : Prop :=
  ∀ i j : Fin k, i.val + 1 = j.val → w j ≠ ((w i).1, !(w i).2)

abbrev Family (d : ℕ) := ∀ k : ℕ, WordD d k → Shape k → Prop

def ssiic (W : Family d) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ w R, W k w R →
    possible w R ∧ reduced w ∧ R 0 (Fin.last k)

noncomputable def walkSum (W : Family d) (k n : ℕ) : ℝ :=
  ∑ w : WordD d k, ∑ t : Visits k n with W k w (shape t), chance w t

noncomputable def term (p : PolySeq d) (W : Family d) (r i k : ℕ) : ℝ :=
  ∑ j ∈ range r, ∑ w : WordD d k, ∑ R : Shape k with W k w R ∧ orderW w R = j,
    if j ≤ i then atInputs p (i-j) w R else 0

def stsl (d : ℕ) : Family d := fun k w R =>
  possible w R ∧ reduced w ∧ R 0 (Fin.last k) ∧
  ∀ i j : Fin k, R i.castSucc j.castSucc → i = j

def simpleLoop (d : ℕ) : Family d := fun k w R =>
  possible w R ∧ reduced w ∧
  (∀ i j : Fin k, i.val = 0 → j.val+1 = k → w i ≠ ((w j).1, !(w j).2)) ∧
  ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r ∣ s ∧ r*s = k ∧
    (∀ i j : Fin (k+1), R i j ↔ i.val % r = j.val % r) ∧
    (∀ i j : Fin k, i.val % r = j.val % r → w i = w j)

def principal (d : ℕ) (P : Polynomial ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    |f k - ((d:ℝ)-1)^k * P.eval (k:ℝ)| ≤ C * (k:ℝ)^C * ((d:ℝ)-1)^((k:ℝ)/2)

def claim_1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → Even d → ∀ p : PolySeq d, expands p →
    ∀ i : ℕ, ∃ P : Polynomial ℝ,
      principal d P (term p (simpleLoop d) (i+1) i) ∧
      principal d P (term p (stsl d) (i+1) i)

end Audit.A4292s44
