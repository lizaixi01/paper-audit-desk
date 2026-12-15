import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s13

/-- Equations (10) and (11): if for a codeword family the character-weighted
sum over codewords containing `v` vanishes (an identity in `Q(√2)`), then its
rational part, i.e. the sum restricted to even-dimensional codewords, vanishes. -/
def claim_1 : Prop :=
  ∀ (C : Type) [Fintype C] (dim : C → ℕ) (P : C → Prop) (χ : C → ℝ),
    [DecidablePred P] → [DecidablePred fun x => Even (dim x)] →
    (∀ x, χ x = 1 ∨ χ x = -1) →
    (∑ x : C, if P x then χ x * (2 : ℝ) ^ (-(dim x : ℝ) / 2) else 0) = 0 →
    (∑ x : C, if P x ∧ Even (dim x) then χ x * (2 : ℝ) ^ (-(dim x : ℝ) / 2) else 0) = 0

end Audit.A3914s13
