import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s6

noncomputable def fourierAbs {G : Type*} [AddCommGroup G] [Fintype G]
    (B : Set G) (γ : AddChar G ℂ) : ℝ :=
  ‖∑ x : G, Set.indicator B (fun _ => (1 : ℂ)) x * γ x‖

noncomputable def spectrum {G : Type*} [AddCommGroup G] [Fintype G]
    (ε : ℝ) (B : Set G) : Set (AddChar G ℂ) :=
  {γ | ε * (Set.ncard B : ℝ) ≤ fourierAbs B γ}

noncomputable def hasControl {G : Type*} [AddCommGroup G] [Fintype G]
    (ρ : ℝ) (B' : Set G) (Γ : Set (AddChar G ℂ)) : Prop :=
  ∀ x ∈ B', ∀ γ ∈ Γ, ‖1 - γ x‖ ≤ ρ

noncomputable def setSum {G : Type*} [AddCommGroup G]
    (B B' : Set G) : Set G :=
  {z | ∃ x ∈ B, ∃ y ∈ B', x + y = z}

def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (B B' : Set G) (c ε : ℝ),
    0 < c → 0 < ε → ε ≤ 2 →
    ((setSum B B') \ B).ncard ≤ c * ε * B.ncard →
    hasControl (2 * c) B' (spectrum ε B)

end Audit.A3491s6
