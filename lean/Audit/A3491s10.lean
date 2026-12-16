import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s10

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def FT (f : G → ℂ) (γ : AddChar G ℂ) : ℂ := ∑ x, f x * γ x

noncomputable def l1n (f : G → ℂ) : ℝ := ∑ x, ‖f x‖

noncomputable def linfn (f : G → ℂ) : ℝ := sSup (Set.range (fun x => ‖f x‖))

noncomputable def conv (f g : G → ℂ) : G → ℂ := fun x => ∑ y, f y * g (x - y)

def Symm (S : Set G) : Prop := ∀ x ∈ S, -x ∈ S

noncomputable def charC (S : Set G) : G → ℂ := S.indicator (fun _ => (1 : ℂ))

noncomputable def charR (S : Set (AddChar G ℂ)) : AddChar G ℂ → ℝ :=
  S.indicator (fun _ => (1 : ℝ))

def claim_1 : Prop := ∀ {G : Type} [AddCommGroup G] [Fintype G]
  (B B' : Set G) (f : G → ℝ) (Γ : Set (AddChar G ℂ)) (ν : ℝ),
  (∀ x, x ∉ B → f x = 0) →
  (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
  let fC : G → ℂ := fun x => (f x : ℂ)
  let α : ℝ := l1n fC / ((Set.ncard B : ℕ) : ℝ)
  let bf : G → ℂ := fun x => fC x - α * charC B x
  let N : ℝ := ((Fintype.card G : ℕ) : ℝ)
  let SB : Set G := {z : G | ∃ a ∈ B', ∃ b ∈ B', ∃ c ∈ B, a + b + c = z}
  ∑ γ, charR Γ γ * ‖FT bf γ‖ ^ 2 ≥ ν * α * l1n fC * N →
  Symm B' →
  (∀ γ ∈ Γ, ‖FT (charC B') γ‖ ≥ (1 / 2 : ℝ) * ((Set.ncard B : ℕ) : ℝ)) →
  (((Set.ncard (SB \ B) : ℕ) : ℝ) ≤ (1 / 16 : ℝ) * ν * α * ((Set.ncard B : ℕ) : ℝ)) →
  linfn (conv fC (charC B')) ≥ (1 + (1 / 8 : ℝ) * ν) * α * ((Set.ncard B' : ℕ) : ℝ)

end Audit.A3491s10
