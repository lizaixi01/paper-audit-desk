import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10082s1

open Polynomial
abbrev Poly4 := Polynomial (ZMod 4)

noncomputable def shifts (r : ℕ) : Poly4 := X^r - 1

def twoGenerated (r s : ℕ) (a l b : Poly4) : Set (Poly4 × Poly4) :=
  {w | ∃ u v : Poly4, shifts r ∣ w.1 - (u * a + v * l) ∧ shifts s ∣ w.2 - v * b}

def factors (r : ℕ) (f g : Poly4) : Prop := g ∣ f ∧ f ∣ shifts r

def claim_1 : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s → Odd r → Odd s →
    ∀ f₁ g₁ f₂ g₂ l : Poly4, factors r f₁ g₁ → factors s f₂ g₂ →
      let a := f₁ + 2*g₁
      let b := f₂ + 2*g₂
      ∃ l' : Poly4, l'.degree < a.degree ∧
        twoGenerated r s a l' b = twoGenerated r s a l b

end Audit.A10082s1
