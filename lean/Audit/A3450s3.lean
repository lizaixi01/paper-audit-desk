import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s3

noncomputable def avgInner {X : Type*} [Fintype X] (f g : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * (Finset.univ : Finset X).sum (fun x : X => f x * g x)

noncomputable def positivePart {X : Type*} (φ : X → ℝ) : X → ℝ :=
  fun x => max (φ x) 0

noncomputable def IsNormOn {X : Type*} (nrm : (X → ℝ) → ℝ) : Prop :=
  (∀ f : X → ℝ, 0 ≤ nrm f) ∧
  (∀ f : X → ℝ, nrm f = 0 ↔ f = 0) ∧
  (∀ (a : ℝ) (f : X → ℝ), nrm (a • f) = |a| * nrm f) ∧
  (∀ f g : X → ℝ, nrm (f + g) ≤ nrm f + nrm g)

noncomputable def dualNorm {X : Type*} [Fintype X]
    (nrm : (X → ℝ) → ℝ) (φ : X → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f : X → ℝ, nrm f ≤ 1 ∧ r = |avgInner f φ|}

def claim_1 : Prop :=
  ∀ (X : Type*) [Fintype X],
  ∀ (ε η : ℝ), 0 < ε → 0 < η →
  ∀ (μ ν : X → ℝ),
    (∀ x : X, 0 ≤ μ x) →
    (∀ x : X, 0 ≤ ν x) →
    ∀ (nrm : (X → ℝ) → ℝ), IsNormOn nrm →
    (∀ φ : X → ℝ,
      dualNorm nrm φ ≤ η⁻¹ →
        avgInner (fun x : X => μ x - ν x) (positivePart φ) ≤ ε) →
    ∀ (f : X → ℝ),
      (∀ x : X, 0 ≤ f x) →
      (∀ x : X, f x ≤ μ x) →
        ∃ g : X → ℝ,
          (∀ x : X, 0 ≤ g x) ∧
          (∀ x : X, g x ≤ ν x) ∧
          nrm ((fun x : X => (1 + ε)⁻¹ * f x) - g) ≤ η

end Audit.A3450s3
