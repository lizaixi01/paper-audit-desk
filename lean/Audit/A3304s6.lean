import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3304s6

def InducedInFamily {n : ℕ} (P : Type) [Preorder P]
    (f : Finset (Finset (Fin n))) : Prop :=
  ∃ ψ : P → Finset (Fin n),
    (∀ x : P, ψ x ∈ f) ∧
      Function.Injective ψ ∧
        ∀ x y : P, x ≤ y ↔ ψ x ⊆ ψ y

noncomputable def lubellMass (n : ℕ) (f : Finset (Finset (Fin n))) : ℝ :=
  Finset.sum f (fun F => (1 : ℝ) / (Nat.choose n F.card : ℝ))

def claim_1 : Prop :=
  ∀ (P : Type) [Fintype P] [Preorder P],
    (∀ x y : P, x ≤ y → y ≤ x → x = y) →
    ∃ c : ℝ, ∀ (n : ℕ) (f : Finset (Finset (Fin n))),
      ¬ InducedInFamily P f → lubellMass n f ≤ c

end Audit.A3304s6
