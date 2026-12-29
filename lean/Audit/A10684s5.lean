import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10684s5

open Finset
noncomputable def rate (g d u : ℝ) : ℝ :=
  u * (Real.log (1 + g * (d/u)) / Real.log 2)
def allowed {K : ℕ} (d : ℝ) (u : Fin K → ℝ) : Prop :=
  0 ≤ d ∧ (∀ i, 0 ≤ u i) ∧ d + ∑ i, u i ≤ 1
noncomputable def lag {K : ℕ} (g w : Fin K → ℝ) (R d : ℝ) (u : Fin K → ℝ) :=
  -(∑ i, w i * (rate (g i) d (u i) - R))

def claim_1 : Prop :=
  ∀ (K : ℕ) (g : Fin K → ℝ) (R : ℝ), 0 < K → (∀ i, 0 ≤ g i) → 0 < R →
  (¬ ∃ (d : ℝ) (u : Fin K → ℝ), allowed d u ∧ ∀ i, R ≤ rate (g i) d (u i)) ↔
  ∃ w : Fin K → ℝ, (∀ i, 0 ≤ w i) ∧
    ∃ (a : ℝ) (v : Fin K → ℝ), allowed a v ∧ 0 < lag g w R a v ∧
      ∀ (d : ℝ) (u : Fin K → ℝ), allowed d u → lag g w R a v ≤ lag g w R d u

end Audit.A10684s5
