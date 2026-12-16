import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3559s3

noncomputable def shiftValue (p : Polynomial ℂ) (h u : ℂ) : ℂ :=
  p.eval (u + h)

noncomputable def wronksianExpression (Q tildeQ : Polynomial ℂ) (hbar u : ℂ) : ℂ :=
  shiftValue Q (hbar / 2) u * shiftValue tildeQ (-(hbar / 2)) u
    - shiftValue Q (-(hbar / 2)) u * shiftValue tildeQ (hbar / 2) u

noncomputable def TExpression (Q tildeQ : Polynomial ℂ) (hbar u : ℂ) : ℂ :=
  shiftValue Q hbar u * shiftValue tildeQ (-hbar) u
    - shiftValue Q (-hbar) u * shiftValue tildeQ hbar u

noncomputable def claim_1 : Prop :=
  ∀ (L : ℕ) (hbar : ℂ) (Q tildeQ : Polynomial ℂ),
    (∃ c : ℂ, c ≠ 0 ∧ ∀ u : ℂ,
      u ^ L = c * wronksianExpression Q tildeQ hbar u) →
    ∃ (T : Polynomial ℂ) (d : ℂ),
      d ≠ 0 ∧ ∀ u : ℂ,
        T.eval u = d * TExpression Q tildeQ hbar u

end Audit.A3559s3
