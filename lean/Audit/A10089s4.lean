import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Set.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10089s4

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

abbrev Words (r s : ℕ) := (Fin r → ZMod 4) × (Fin s → ZMod 4)
def vectors4 (r s : ℕ) (a l b : Poly4) : Set (Words r s) :=
  {w | (toPoly4 w.1, toPoly4 w.2) ∈ twoGenerated r s a l b}

def freeAt (r s : ℕ) (a l b : Poly4) : Prop :=
  ∃ V : Submodule (ZMod 4) (Words r s), (V : Set (Words r s)) = vectors4 r s a l b ∧
    Module.Free (ZMod 4) V

def claim_1 : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s → Odd r → Odd s →
    ∀ a l b ah lh bh : Poly4, genFour r a → genFour s b → a.Monic → b.Monic →
      dualGen r s a l b ah lh bh →
      freeAt r s a l b →
      ∀ d : Poly4, d.Monic → gcdFour a l d →
        ah.reverse * d = shifts r ∧
        (∀ h : Poly4, h.Monic → gcdFour b l h → bh.reverse * (a*b) = shifts s * h) ∧
        ∀ ν A Q : Poly4, lh.reverse * a = ν * shifts r →
          l = d * A → a.reverse = d.reverse * Q →
          ∃ inv : Poly4, Q ∣ A.reverse * inv - 1 ∧
            Q ∣ (X^b.natDegree * ν - X^(Nat.lcm r s + l.natDegree) * inv)

end Audit.A10089s4
