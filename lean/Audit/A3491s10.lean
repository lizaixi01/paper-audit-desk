import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s10

noncomputable def paperNorm1 {G : Type*} [Fintype G] [DecidableEq G]
    (f : G → ℂ) : ℝ := ∑ x, ‖f x‖

noncomputable def paperFourier {G : Type*} [Fintype G] [DecidableEq G]
    [AddCommGroup G] (f : G → ℂ) (γ : AddChar G ℂ) : ℂ :=
  ∑ x, f x * γ x

noncomputable def paperBalancedFourier {G : Type*} [Fintype G] [DecidableEq G]
    [AddCommGroup G] (B : Finset G) (f : B → ℝ) (α : ℝ)
    (γ : AddChar G ℂ) : ℂ :=
  paperFourier (fun x => if h : x ∈ B then (f ⟨x, h⟩ : ℂ) - (α : ℂ) else 0) γ

noncomputable def paperSetFourier {G : Type*} [Fintype G] [DecidableEq G]
    [AddCommGroup G] (S : Finset G) (γ : AddChar G ℂ) : ℂ :=
  paperFourier (fun x => if x ∈ S then 1 else 0) γ

noncomputable def paperConv {G : Type*} [Fintype G] [DecidableEq G]
    [AddCommGroup G] (B : Finset G) (f : B → ℝ) (B' : Finset G)
    (x : G) : ℂ :=
  ∑ y : B, ∑ y' ∈ B', if (y : G) + y' = x then (f y : ℂ) else 0

noncomputable def paperTwoBPrimePlusB {G : Type*} [Fintype G] [DecidableEq G]
    [AddCommGroup G] (B B' : Finset G) : Finset G :=
  B'.biUnion (fun x => B'.biUnion (fun y => B.image (fun z => x + y + z)))

def claim_1 : Prop :=
  ∀ (G : Type*) [Fintype G] [DecidableEq G] [AddCommGroup G],
    ∀ (B B' : Finset G) (Γ : Finset (AddChar G ℂ)),
      ∀ (f : B → ℝ),
      (∀ y : B, 0 ≤ f y ∧ f y ≤ 1) →
      (∀ x : G, x ∈ B' ↔ -x ∈ B') →
      ∀ (α ν : ℝ),
        α = (∑ y : B, ‖(f y : ℂ)‖) / (B.card : ℝ) →
        ν * α * (∑ y : B, ‖(f y : ℂ)‖) * (Fintype.card G : ℝ) ≤
          ∑ γ ∈ Γ, ‖paperBalancedFourier B f α γ‖ ^ 2 →
        (∀ γ ∈ Γ,
          (B.card : ℝ) / 2 ≤ ‖paperSetFourier B' γ‖) →
        ((paperTwoBPrimePlusB B B') \ B).card ≤
          (2 : ℝ) ^ (-4 : ℤ) * ν * α * (B.card : ℝ) →
        ∃ x : G,
          (1 + (2 : ℝ) ^ (-3 : ℤ) * ν) * α * (B'.card : ℝ) ≤
            ‖paperConv B f B' x‖

end Audit.A3491s10
