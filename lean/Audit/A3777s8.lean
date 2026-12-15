import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3777s8

structure AugGraph (m n : ℕ) where
  E1 : Finset (Fin m × Fin n)
  E2 : Finset ((Fin m × Fin n) × (Fin m × Fin n))

def halves {m n : ℕ} (e : (Fin m × Fin n) × (Fin m × Fin n)) :
    Finset (Fin m × Fin n) := {e.1, e.2}

def twoCells {m n : ℕ} (G : AugGraph m n) : Finset (Fin m × Fin n) :=
  G.E2.biUnion halves

def Occupied {m n : ℕ} (G : AugGraph m n) (c : Fin m × Fin n) : Prop :=
  c ∈ G.E1 ∨ c ∈ twoCells G

def Nondeg {m n : ℕ} (e : (Fin m × Fin n) × (Fin m × Fin n)) : Prop :=
  e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2

def AllNondeg {m n : ℕ} (G : AugGraph m n) : Prop :=
  ∀ e ∈ G.E2, Nondeg e

def ValidTwo {m n : ℕ} (G : AugGraph m n) : Prop :=
  ∀ e ∈ G.E2, e.1 ≠ e.2

def Simple {m n : ℕ} (G : AugGraph m n) : Prop :=
  Disjoint G.E1 (twoCells G) ∧
    ∀ e ∈ G.E2, ∀ f ∈ G.E2, e ≠ f → Disjoint (halves e) (halves f)

def C4Free {m n : ℕ} (E : Finset (Fin m × Fin n)) : Prop :=
  ¬ ∃ i k : Fin m, ∃ j l : Fin n,
    i ≠ k ∧ j ≠ l ∧
      (i, j) ∈ E ∧ (i, l) ∈ E ∧ (k, j) ∈ E ∧ (k, l) ∈ E

def Cond1 {m n : ℕ} (G : AugGraph m n) : Prop := C4Free G.E1

def Cond2 {m n : ℕ} (G : AugGraph m n) : Prop :=
  ¬ ∃ e ∈ G.E2, Nondeg e ∧
    Occupied G (e.1.1, e.2.2) ∧ Occupied G (e.2.1, e.1.2)

def Cond3 {m n : ℕ} (G : AugGraph m n) : Prop :=
  ¬ ∃ e ∈ G.E2, ∃ k : Fin m, ∃ l : Fin n,
    (k, l) ≠ e.1 ∧ (k, l) ≠ e.2 ∧
    k ≠ e.1.1 ∧ k ≠ e.2.1 ∧ l ≠ e.1.2 ∧ l ≠ e.2.2 ∧
    Occupied G (k, l) ∧ Occupied G (k, e.1.2) ∧ Occupied G (k, e.2.2) ∧
    Occupied G (e.1.1, l) ∧ Occupied G (e.2.1, l) ∧
    (Nondeg e →
      (k, l) ≠ (k, e.1.2) ∧
      (k, l) ≠ (k, e.2.2) ∧
      (k, l) ≠ (e.1.1, l) ∧
      (k, l) ≠ (e.2.1, l) ∧
      (k, e.1.2) ≠ (k, e.2.2) ∧
      (k, e.1.2) ≠ (e.1.1, l) ∧
      (k, e.1.2) ≠ (e.2.1, l) ∧
      (k, e.2.2) ≠ (e.1.1, l) ∧
      (k, e.2.2) ≠ (e.2.1, l) ∧
      (e.1.1, l) ≠ (e.2.1, l))

def NoGenC4 {m n : ℕ} (G : AugGraph m n) : Prop :=
  Cond1 G ∧ Cond2 G ∧ Cond3 G

def EdgeCount {m n : ℕ} (G : AugGraph m n) : ℕ :=
  G.E1.card + G.E2.card

noncomputable def zar (m n : ℕ) : ℕ :=
  sSup (({0} : Set ℕ) ∪
    {t : ℕ | ∃ E : Finset (Fin m × Fin n), C4Free E ∧ t = E.card})

noncomputable def limNondegMax (m n : ℕ) : ℕ :=
  sSup (({0} : Set ℕ) ∪
    {t : ℕ | ∃ G : AugGraph m n,
      ValidTwo G ∧ Simple G ∧ AllNondeg G ∧ NoGenC4 G ∧
        G.E1.card = zar m n ∧ t = EdgeCount G})

def claim_1 : Prop := limNondegMax 5 4 = 11

end Audit.A3777s8
