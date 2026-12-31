import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s29

def IsPolicy (S A : Type) [Fintype A] (π : S → A → ℝ) : Prop :=
  ∀ s : S, (∀ a : A, 0 ≤ π s a) ∧ ∑ a : A, π s a = 1

def IsTransitionKernel (S A : Type) [Fintype S] (P : S → A → S → ℝ) : Prop :=
  ∀ (s : S) (a : A), (∀ s' : S, 0 ≤ P s a s' ∧ P s a s' ≤ 1) ∧ ∑ s' : S, P s a s' = 1

def policyTransitionMatrix (S A : Type) [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) : Matrix S S ℝ :=
  fun s' s => ∑ a : A, P s a s' * π s a

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (P : S → A → S → ℝ) (π π' : S → A → ℝ) (γ : ℝ),
    0 ≤ γ → γ < 1 →
    IsTransitionKernel S A P →
    IsPolicy S A π →
    IsPolicy S A π' →
    let Pπ := policyTransitionMatrix S A P π
    let Pπ' := policyTransitionMatrix S A P π'
    let G := (1 - γ • Pπ)⁻¹
    let Gbar := (1 - γ • Pπ')⁻¹
    let Δ := Pπ' - Pπ
    G⁻¹ - Gbar⁻¹ = (1 - γ • Pπ) - (1 - γ • Pπ') ∧
    (1 - γ • Pπ) - (1 - γ • Pπ') = γ • Δ ∧
    Gbar - G = γ • (Gbar * Δ * G)

end Audit.A10246s29
