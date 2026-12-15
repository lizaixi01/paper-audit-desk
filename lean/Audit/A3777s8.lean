import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3777s8

def CellM (m n : ℕ) := Fin m × Fin n

def c4Free (m n : ℕ) (E : Finset (CellM m n)) : Prop :=
  ∀ i k : Fin m, ∀ j l : Fin n, i ≠ k → j ≠ l →
    ¬ (((i, j) ∈ E) ∧ ((i, l) ∈ E) ∧ ((k, j) ∈ E) ∧ ((k, l) ∈ E))

noncomputable def zar (m n : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ E : Finset (CellM m n), c4Free m n E ∧ E.card = t}

def TwoEdge (m n : ℕ) := CellM m n × CellM m n

def nondeg {m n : ℕ} (e : TwoEdge m n) : Prop :=
  e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2

def occupied {m n : ℕ} (E₁ : Finset (CellM m n)) (E₂ : Finset (TwoEdge m n))
    (c : CellM m n) : Prop :=
  c ∈ E₁ ∨ ∃ e ∈ E₂, e.1 = c ∨ e.2 = c

def simpleAug {m n : ℕ} (E₁ : Finset (CellM m n)) (E₂ : Finset (TwoEdge m n)) : Prop :=
  (∀ e ∈ E₂, e.1 ∉ E₁ ∧ e.2 ∉ E₁) ∧
  (∀ e ∈ E₂, ∀ e' ∈ E₂, e ≠ e' →
    e'.1 ≠ e.1 ∧ e'.1 ≠ e.2 ∧ e'.2 ≠ e.1 ∧ e'.2 ≠ e.2)

def fiveCells {m n : ℕ} (i k p : Fin m) (j l q : Fin n) : List (CellM m n) :=
  [(k, l), (k, j), (k, q), (i, l), (p, l)]

def genC4 {m n : ℕ} (E₁ : Finset (CellM m n)) (E₂ : Finset (TwoEdge m n)) : Prop :=
  (¬ c4Free m n E₁) ∨
  (∃ e ∈ E₂, nondeg e ∧
      occupied E₁ E₂ (e.1.1, e.2.2) ∧ occupied E₁ E₂ (e.2.1, e.1.2)) ∨
  (∃ e ∈ E₂, ∃ k : Fin m, ∃ l : Fin n,
      k ≠ e.1.1 ∧ k ≠ e.2.1 ∧ l ≠ e.1.2 ∧ l ≠ e.2.2 ∧
      (∀ c ∈ fiveCells e.1.1 k e.2.1 e.1.2 l e.2.2, occupied E₁ E₂ c) ∧
      (nondeg e → List.Pairwise (fun a b => a ≠ b)
        (fiveCells e.1.1 k e.2.1 e.1.2 l e.2.2)))

def claim_1 : Prop :=
  ∀ (E₁ : Finset (CellM 5 4)) (E₂ : Finset (TwoEdge 5 4)),
    c4Free 5 4 E₁ →
    simpleAug E₁ E₂ →
    (∀ e ∈ E₂, nondeg e) →
    E₁.card = zar 5 4 →
    ¬ genC4 E₁ E₂ →
    E₁.card + E₂.card ≤ 11

end Audit.A3777s8
