import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10089s1

open Polynomial
abbrev Poly4 := Polynomial (ZMod 4)

noncomputable def shifts (r : ℕ) : Poly4 := X^r - 1

def twoGenerated (r s : ℕ) (a l b : Poly4) : Set (Poly4 × Poly4) :=
  {w | ∃ u v : Poly4, shifts r ∣ w.1 - (u * a + v * l) ∧ shifts s ∣ w.2 - v * b}

def factors (r : ℕ) (f g : Poly4) : Prop := g ∣ f ∧ f ∣ shifts r


def genFour (r : ℕ) (a : Poly4) : Prop :=
  ∃ f g : Poly4, factors r f g ∧ a = f + 2*g

noncomputable def toPoly4 {n : ℕ} (u : Fin n → ZMod 4) : Poly4 :=
  ∑ i, C (u i) * X^i.val

def dualGen (r s : ℕ) (a l b ah lh bh : Poly4) : Prop :=
  ∀ (x : Fin r → ZMod 4) (y : Fin s → ZMod 4),
    (toPoly4 x,toPoly4 y) ∈ twoGenerated r s ah lh bh ↔
    ∀ (u : Fin r → ZMod 4) (v : Fin s → ZMod 4),
      (toPoly4 u,toPoly4 v) ∈ twoGenerated r s a l b →
      (∑ i, u i * x i) + (∑ j, v j * y j) = 0

def gcdFour (a l d : Poly4) : Prop :=
  d ∣ a ∧ d ∣ l ∧ ∀ h : Poly4, h ∣ a → h ∣ l → h ∣ d

def claim_1 : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s → Odd r → Odd s →
    ∀ a l b ah lh bh : Poly4, genFour r a → genFour s b → a.Monic → b.Monic →
      dualGen r s a l b ah lh bh →
      ∀ d : Poly4, gcdFour b l d →
        ∃ μ : Poly4, bh.reverse * a * b = μ * shifts s * d

end Audit.A10089s1
