import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10098s3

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

abbrev Poly2 := Polynomial (ZMod 2)

noncomputable def redFour (p : Poly4) : Poly2 :=
  p.map (ZMod.castHom (by decide : (2:ℕ) ∣ 4) (ZMod 2))

def gcdTwo (u v g : Poly2) : Prop :=
  g ∣ u ∧ g ∣ v ∧ ∀ h : Poly2, h ∣ u → h ∣ v → h ∣ g

def repNu (r : ℕ) (a lh ν : Poly4) : Prop :=
  lh.reverse * a = ν * shifts r

def pairAQ (a l : Poly4) (g A Q : Poly2) : Prop :=
  redFour l = g * A ∧ (redFour a).reverse = g.reverse * Q

def claim_1 : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s → Odd r → Odd s →
    ∀ a l b ah lh bh : Poly4, genFour r a → genFour s b → a.Monic → b.Monic →
      dualGen r s a l b ah lh bh →
      ∀ g : Poly2, gcdTwo (redFour a) (redFour l) g →
        let k := Nat.lcm r s
        let t := (redFour l).natDegree
        let u := (redFour b).natDegree
        redFour (ah.reverse) * g = X^r - 1 ∧
        (∀ d : Poly2, gcdTwo (redFour b) (redFour l) d →
          redFour (bh.reverse) * (redFour a * redFour b) = (X^s - 1) * d) ∧
        ∀ (ν : Poly4) (A Q : Poly2), repNu r a lh ν → pairAQ a l g A Q →
          ∃ inv : Poly2, Q ∣ A.reverse * inv - 1 ∧
            Q ∣ (X^u * redFour ν - X^(k+t) * inv)

end Audit.A10098s3
