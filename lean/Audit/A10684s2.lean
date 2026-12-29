import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10684s2

open Finset
noncomputable def rate (g d u : ℝ) : ℝ :=
  u * (Real.log (1 + g * (d/u)) / Real.log 2)
def allowed {K : ℕ} (d : ℝ) (u : Fin K → ℝ) : Prop :=
  0 ≤ d ∧ (∀ i, 0 ≤ u i) ∧ d + ∑ i, u i ≤ 1

def claim_1 : Prop :=
  ∀ (K : ℕ) (g : Fin K → ℝ) (i : Fin K), (∀ j, 0 ≤ g j) →
  ∀ (d e : ℝ) (u v : Fin K → ℝ), allowed d u → allowed e v →
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    a * rate (g i) d (u i) + (1-a) * rate (g i) e (v i) ≤
    rate (g i) (a*d + (1-a)*e) (a*u i + (1-a)*v i)

end Audit.A10684s2
