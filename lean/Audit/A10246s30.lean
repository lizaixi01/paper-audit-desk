import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s30

open scoped BigOperators

def IsTransitionProb {S A : Type} [Fintype S] (P : S → A → S → ℝ) : Prop :=
  ∀ s a, (∀ s', 0 ≤ P s a s') ∧ (∑ s', P s a s') = 1

def IsInitialDistribution {S : Type} [Fintype S] (μ : S → ℝ) : Prop :=
  (∀ s, 0 ≤ μ s) ∧ (∑ s, μ s) = 1

def IsStationaryPolicy {S A : Type} [Fintype A] (π : S → A → ℝ) : Prop :=
  (∀ s a, 0 ≤ π s a) ∧ (∀ s, (∑ a, π s a) = 1)

def policyMatrix {S A : Type} [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) : Matrix S S ℝ :=
  fun s' s => ∑ a, π s a * P s a s'

def matVec {S : Type} [Fintype S]
    (M : Matrix S S ℝ) (v : S → ℝ) : S → ℝ :=
  fun s' => ∑ s, M s' s * v s

noncomputable def matOne (S : Type) : Matrix S S ℝ :=
  letI := Classical.decEq S
  Matrix.diagonal (fun _ : S => (1 : ℝ))

noncomputable def matrixInv {S : Type} [Fintype S]
    (M : Matrix S S ℝ) : Matrix S S ℝ :=
  letI := Classical.decEq S
  M⁻¹

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A],
    ∀ (P : S → A → S → ℝ) (μ : S → ℝ) (γ : ℝ) (π π' : S → A → ℝ),
      IsTransitionProb P →
      IsInitialDistribution μ →
      IsStationaryPolicy π →
      IsStationaryPolicy π' →
      (0 ≤ γ ∧ γ < 1) →
      let Ppi := policyMatrix P π
      let Ppi' := policyMatrix P π'
      let G := matrixInv ((matOne S) - γ • Ppi)
      let Gbar := matrixInv ((matOne S) - γ • Ppi')
      let Delta := Ppi' - Ppi
      let dpi := fun s => (1 - γ) * matVec G μ s
      let dpi' := fun s => (1 - γ) * matVec Gbar μ s
      (dpi' - dpi = (fun s => (1 - γ) * matVec (Gbar - G) μ s)) ∧
      ((fun s => (1 - γ) * matVec (Gbar - G) μ s) =
        (fun s => γ * (1 - γ) * matVec (Gbar * Delta * G) μ s)) ∧
      ((fun s => γ * (1 - γ) * matVec (Gbar * Delta * G) μ s) =
        (fun s => γ * matVec Gbar (matVec Delta dpi) s))

end Audit.A10246s30
