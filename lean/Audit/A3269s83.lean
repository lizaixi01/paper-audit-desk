import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3269s83

open Finset Polynomial

def punctured {F : Type} [Field F] [Fintype F] [DecidableEq F] : Finset F :=
  univ.filter (fun x : F => x ≠ 0)

def wordValues {F : Type} [Field F] [DecidableEq F] (D : Finset F) (u : D → F) (x : F) : F :=
  if h : x ∈ D then u ⟨x,h⟩ else 0

noncomputable def interpolated {F : Type} [Field F] [DecidableEq F] (D : Finset F) (u : D → F) : F[X] :=
  ∑ x ∈ D, Polynomial.C (wordValues D u x) * Lagrange.basis D id x

noncomputable def disagreements {F : Type} [Field F] [DecidableEq F]
    (D : Finset F) (w : D → F) (p : F[X]) : ℕ := by
  classical
  exact (univ.filter (fun a : D => w a ≠ p.eval a.val)).card

def atRadius {F : Type} [Field F] [DecidableEq F] (D : Finset F) (k : ℕ) (w : D → F) : Prop :=
  (∀ p : F[X], p.degree < (k : WithBot ℕ) → D.card - k ≤ disagreements D w p) ∧
  ∃ p : F[X], p.degree < (k : WithBot ℕ) ∧ disagreements D w p = D.card - k

def holeSpec {F : Type} [Field F] [DecidableEq F] (D : Finset F) (k : ℕ) : Prop :=
  ∀ w : D → F, atRadius D k w ↔ (interpolated D w).degree = (k : WithBot ℕ)

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [CharP F p],
    Fintype.card F = p → ∀ k : ℕ, 1 ≤ k → k < p - 1 → holeSpec (punctured (F := F)) k

end Audit.A3269s83
