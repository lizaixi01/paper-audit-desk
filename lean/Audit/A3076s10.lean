import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s10

def oneS {V : Type*} [DecidableEq V] (S : Finset V) : (Finset V) → ℝ :=
  fun T => if T = S then 1 else 0

def tAB {V : Type*} [DecidableEq V] (A B : Finset V) : (Finset V) → ℝ :=
  oneS (A ∪ B) - oneS A - oneS B + oneS (A ∩ B)

def QGens {V : Type*} [DecidableEq V] : Set ((Finset V) → ℝ) :=
  Set.range (fun p : (Finset V) × (Finset V) => tAB p.1 p.2) ∪
  Set.range (fun A : Finset V => oneS A)

def inQV {V : Type*} [DecidableEq V] (f : (Finset V) → ℝ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℝ) (s : Fin n → (Finset V) → ℝ) (c : ℝ),
    (∀ i, 0 ≤ a i) ∧ (∀ i, s i ∈ QGens) ∧
    f - c • oneS ∅ = ∑ i, a i • s i

def hH {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Finset V)) : (Finset V) → ℝ :=
  let deg (v : V) : ℝ := (E.filter (fun e => v ∈ e)).card
  (-oneS (Finset.univ : Finset V)) + (E.sum oneS) -
    ((Finset.univ : Finset V).sum (fun v => (deg v - 1) • oneS {v}))

def IsForest {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Finset V)) : Prop :=
  (∀ e ∈ E, e.card = 2) ∧
  ∀ S : Finset V, S ≠ ∅ → (E.filter (fun e => e ⊆ S)).card < S.card

def claim_1 : Prop :=
  ∀ (V : Type*) (inst : Fintype V) (de : DecidableEq V) (E : Finset (Finset V)),
    IsForest E →
    inQV (-(hH E))

end Audit.A3076s10
