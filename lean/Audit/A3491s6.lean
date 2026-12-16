import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s6

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def cabs (z : ℂ) : ℝ :=
  Real.sqrt (z.re * z.re + z.im * z.im)

def ind (B : Finset G) : G → ℂ := fun x => if x ∈ B then 1 else 0

noncomputable def l1 (f : G → ℂ) : ℝ := ∑ x, cabs (f x)

noncomputable def four (f : G → ℂ) (γ : AddChar G ℂ) : ℂ :=
  ∑ x, f x * γ x

noncomputable def spectrum (f : G → ℂ) (ε : ℝ) : Finset (AddChar G ℂ) :=
  Finset.univ.filter (fun γ => ε * l1 f ≤ cabs (four f γ))

noncomputable def control (B : Finset G) (ε : ℝ)
    (Γ : Finset (AddChar G ℂ)) : Prop :=
  ∀ x ∈ B, ∀ γ ∈ Γ, cabs (1 - γ x) ≤ ε

def claim_1 : Prop :=
  ∀ (B B' : Finset G) (c ε : ℝ), 0 < c → 0 ≤ ε → ε ≤ 1 →
    ((((B ×ˢ B').image (fun p => p.1 + p.2)).filter (fun x => x ∉ B)).card : ℝ) ≤
      c * ε * (B.card : ℝ) →
    control B' (2 * c) (spectrum (ind B) ε)

end Audit.A3491s6
