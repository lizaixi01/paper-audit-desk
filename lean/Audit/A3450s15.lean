import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s15

open scoped Classical

noncomputable def avgProduct {X : Type} [Fintype X] (f g : X → ℝ) : ℝ :=
  ((Fintype.card X : ℝ)⁻¹) * ∑ x : X, f x * g x

noncomputable def assocMeasure {X : Type} [DecidableEq X] (p : ℝ) (U : Finset X) : X → ℝ :=
  fun x => if x ∈ U then p⁻¹ else 0

noncomputable def randomSetProb {X : Type} [Fintype X] [DecidableEq X]
    (p : ℝ) (E : Finset X → Prop) : ℝ :=
  ∑ U ∈ (Finset.univ : Finset X).powerset,
    if E U then p ^ U.card * (1 - p) ^ (Fintype.card X - U.card) else 0

def claim_1 : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X],
  ∀ (p c lam : ℝ), 0 < p → p ≤ 1 → 0 < lam → lam ≤ c →
  ∀ (xi : X → ℝ), (∀ x, 0 < xi x) → (∀ x, |xi x| ≤ c) →
  randomSetProb (X := X) p
    (fun U => lam ≤ |avgProduct (X := X) (fun x => assocMeasure p U x - 1) xi|) ≤
  2 * Real.exp (-(lam ^ 2 * p * (Fintype.card X : ℝ) / (3 * c ^ 2)))

end Audit.A3450s15
