import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3761s51

def nbrs {V : Type} [DecidableEq V] [Fintype V] (E : Finset (V × V)) (v : V) : Finset V :=
  Finset.univ.filter fun x => (v, x) ∈ E ∨ (x, v) ∈ E
def degOf {V : Type} [DecidableEq V] [Fintype V] (E : Finset (V × V)) (v : V) : ℕ :=
  (nbrs E v).card
def lev1 {V : Type} [DecidableEq V] [Fintype V] (E : Finset (V × V)) (w : V) : Finset V :=
  nbrs E w
def lev2 {V : Type} [DecidableEq V] [Fintype V] (E : Finset (V × V)) (w : V) : Finset V :=
  Finset.univ.filter fun x => x ≠ w ∧ x ∉ nbrs E w ∧ ∃ y ∈ nbrs E w, (y, x) ∈ E ∨ (x, y) ∈ E
def edges12 {V : Type} [DecidableEq V] [Fintype V] (E : Finset (V × V)) (w : V) : Finset (V × V) :=
  E.filter fun p => (p.1 ∈ lev1 E w ∧ p.2 ∈ lev2 E w) ∨ (p.2 ∈ lev1 E w ∧ p.1 ∈ lev2 E w)
def claim_1 : Prop :=
  ∀ {V : Type} [DecidableEq V] [Fintype V] (A B : Finset V) (E : Finset (V × V)) (w : V),
    Disjoint A B →
    A ∪ B = Finset.univ →
    (∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ B) →
    w ∈ A →
    (∀ x, degOf E x ≤ degOf E w) →
    2 ≤ degOf E w →
    (∀ v, 0 < degOf E v) →
    ∀ v ∈ lev1 E w,
      (1 : ℝ) / ((degOf E w : ℝ) * (degOf E v : ℝ)) =
        ∑ u ∈ Finset.univ.filter (fun u => (u, v) ∈ edges12 E w),
          (1 : ℝ) / ((degOf E w : ℝ) * (degOf E v : ℝ) * ((degOf E v : ℝ) - 1))

end Audit.A3761s51
