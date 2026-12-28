import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s34

open scoped Classical

def claim1HasEdgeBetween {V : Type} (R : V → V → Prop)
    (A B : Finset V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, R x y

noncomputable def claim1OrderedEdgeCount {V : Type} [Fintype V]
    [DecidableEq V] (E : V → V → Prop) : ℕ :=
  (Finset.univ.filter (fun p : V × V => E p.1 p.2)).card

noncomputable def claim1TriangleCount {V : Type} [Fintype V]
    [DecidableEq V] {k : ℕ} (R : V → V → Prop)
    (part : Fin k → Finset V) (p q r : Fin k) : ℕ :=
  (Finset.univ.filter
    (fun t : V × (V × V) =>
      t.1 ∈ part p ∧ t.2.1 ∈ part q ∧ t.2.2 ∈ part r ∧
      R t.1 t.2.1 ∧ R t.2.1 t.2.2 ∧ R t.1 t.2.2)).card

def claim1IsUnionOfBlockPairs {V : Type} {k : ℕ}
    (G : SimpleGraph V) (part : Fin k → Finset V)
    (E : V → V → Prop) : Prop :=
  ∃ C : Fin k → Fin k → Prop,
    (∀ p q : Fin k, C p q → C q p) ∧
    (∀ x y : V,
      E x y ↔ G.Adj x y ∧
        ∃ p q : Fin k, C p q ∧ x ∈ part p ∧ y ∈ part q)

def claim_1 : Prop :=
  ∀ a : ℝ, a > 0 → ∃ K : ℕ,
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      ∃ (k : ℕ) (part : Fin k → Finset (Fin n))
        (E : Fin n → Fin n → Prop),
        1 ≤ k ∧ k ≤ K ∧
        (∀ p q : Fin k, p ≠ q →
          ∀ x : Fin n, x ∈ part p → x ∈ part q → False) ∧
        (∀ x : Fin n, ∃ p : Fin k, x ∈ part p) ∧
        (∀ p : Fin k,
          (part p).card = n / k ∨
          (part p).card = (n + k - 1) / k) ∧
        (∀ x y : Fin n, E x y ↔ E y x) ∧
        (∀ x : Fin n, ¬ E x x) ∧
        (claim1OrderedEdgeCount E : ℝ) / 2 ≤ a * (n : ℝ) ^ 2 ∧
        claim1IsUnionOfBlockPairs G part E ∧
        (∀ p : Fin k, ∀ x y : Fin n,
          x ∈ part p → y ∈ part p → G.Adj x y → E x y) ∧
        (let G' : Fin n → Fin n → Prop :=
            (fun x y => G.Adj x y ∧ ¬ E x y);
          ∀ p q r : Fin k,
            claim1HasEdgeBetween G' (part p) (part q) →
            claim1HasEdgeBetween G' (part q) (part r) →
            claim1HasEdgeBetween G' (part p) (part r) →
            (claim1TriangleCount G' part p q r : ℝ) ≥
              a ^ 3 * ((part p).card : ℝ) * ((part q).card : ℝ) *
                ((part r).card : ℝ) / 128)

end Audit.A3450s34
