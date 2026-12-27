import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10082s2

open Polynomial
abbrev Poly4 := Polynomial (ZMod 4)

noncomputable def shifts (r : ℕ) : Poly4 := X^r - 1

def twoGenerated (r s : ℕ) (a l b : Poly4) : Set (Poly4 × Poly4) :=
  {w | ∃ u v : Poly4, shifts r ∣ w.1 - (u * a + v * l) ∧ shifts s ∣ w.2 - v * b}

def factors (r : ℕ) (f g : Poly4) : Prop := g ∣ f ∧ f ∣ shifts r

def doubleSub (r s : ℕ) (C : Set (Poly4 × Poly4)) : Prop :=
  (0,0) ∈ C ∧
  (∀ u ∈ C, ∀ v ∈ C, u + v ∈ C) ∧
  (∀ u ∈ C, ∀ a : Poly4, (a * u.1, a * u.2) ∈ C) ∧
  ∀ u ∈ C, ∀ v : Poly4 × Poly4,
    shifts r ∣ v.1 - u.1 → shifts s ∣ v.2 - u.2 → v ∈ C

def claim_1 : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s → Odd r → Odd s →
  ∀ C : Set (Poly4 × Poly4), doubleSub r s C →
    (∃ f₁ g₁ : Poly4, factors r f₁ g₁ ∧ C = twoGenerated r s (f₁+2*g₁) 0 0) ∨
    (∃ l f₂ g₂ h : Poly4, factors s f₂ g₂ ∧ shifts s = g₂ * h ∧
      shifts r ∣ h*l ∧ C = twoGenerated r s 0 l (f₂+2*g₂)) ∨
    (∃ f₁ g₁ l f₂ g₂ h : Poly4, factors r f₁ g₁ ∧ factors s f₂ g₂ ∧
      shifts s = g₂ * h ∧ l.degree < (f₁+2*g₁).degree ∧
      f₁+2*g₁ ∣ h*l ∧ C = twoGenerated r s (f₁+2*g₁) l (f₂+2*g₂))

end Audit.A10082s2
