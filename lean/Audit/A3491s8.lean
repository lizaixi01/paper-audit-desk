import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s8

open scoped BigOperators Classical

abbrev Characters (N : ℕ) := Additive (AddChar (ZMod N) Circle)

def value {N : ℕ} (γ : Characters N) (x : ZMod N) : ℂ :=
  ((Additive.toMul γ x : Circle) : ℂ)

noncomputable def bohr {N : ℕ} [NeZero N] (Γ : Finset (Characters N))
    (ρ : Characters N → ℝ) : Finset (ZMod N) :=
  Finset.univ.filter (fun x => ∀ γ ∈ Γ, ‖value γ x - 1‖ < ρ γ)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  (∀ (N : ℕ) [NeZero N], Nat.Prime N →
    ∀ (A B : Finset (Characters N)) (a b : Characters N → ℝ),
      (∀ γ ∈ A, 0 ≤ a γ ∧ a γ ≤ 2) →
      (∀ γ ∈ B, 0 ≤ b γ ∧ b γ ≤ 2) →
      ((bohr A a ∩ bohr B b).card : ℝ) ≥
        (∏ γ ∈ B, b γ/4) * ((bohr A a).card : ℝ)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], Nat.Prime N →
    ∀ (A : Finset (Characters N)) (a : Characters N → ℝ),
      (∀ γ ∈ A, 0 ≤ a γ ∧ a γ ≤ 2) →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        ((bohr A (fun γ => t*a γ)).card : ℝ) ≥
        t^(C*(A.card:ℝ))*((bohr A a).card:ℝ))

end Audit.A3491s8
