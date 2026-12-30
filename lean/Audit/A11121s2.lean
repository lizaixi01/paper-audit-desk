import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11121s2

open Finset
open scoped Classical
variable {X : Type} [Fintype X]

def lowCost14 (H : Finset (Finset X)) (p : ℝ) : Prop :=
  ∃ G : Finset (Finset X), (∀ A ∈ H, ∃ B ∈ G, B ⊆ A) ∧
    (∑ B ∈ G, p ^ B.card) ≤ 1/2

noncomputable def chance14 (H : Finset (Finset X)) (m : ℕ) : ℝ :=
  let U := (univ : Finset X).powersetCard m
  ((U.filter (fun W => ∃ S ∈ H, S ⊆ W)).card : ℝ) / U.card

def claim_1 : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 2 ≤ M ∧
    ∀ ℓ : ℝ, M ≤ ℓ → ∀ (X : Type) [Fintype X] (H : Finset (Finset X)) (p : ℝ),
    H.Nonempty → (∀ S ∈ H, (S.card : ℝ) ≤ ℓ) → p ∈ Set.Icc (0:ℝ) 1 →
    ¬ lowCost14 H p → ∀ m : ℕ, m ≤ Fintype.card X →
      |(m : ℝ) - L * p * Real.logb 2 ℓ * Fintype.card X| < 1 →
        1 - ε ≤ chance14 H m

end Audit.A11121s2
