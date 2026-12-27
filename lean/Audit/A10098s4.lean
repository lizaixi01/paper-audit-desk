import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Fintype.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Set.Card
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10098s4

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


abbrev Words (r s : ℕ) := (Fin r → ZMod 4) × (Fin s → ZMod 4)
def vectors4 (r s : ℕ) (a l b : Poly4) : Set (Words r s) :=
  {w | (toPoly4 w.1, toPoly4 w.2) ∈ twoGenerated r s a l b}

def freeAt (r s : ℕ) (a l b : Poly4) : Prop :=
  ∃ V : Submodule (ZMod 4) (Words r s), (V : Set (Words r s)) = vectors4 r s a l b ∧
    Module.Free (ZMod 4) V

def dual4 {r s : ℕ} (W : Set (Words r s)) : Set (Words r s) :=
  {z | ∀ w ∈ W, (∑ i, w.1 i * z.1 i) + (∑ j, w.2 j * z.2 j) = 0}

def orth4 {r : ℕ} (U : Set (Fin r → ZMod 4)) : Set (Fin r → ZMod 4) :=
  {y | ∀ x ∈ U, (∑ i, x i * y i) = 0}

def gcdFour (a l d : Poly4) : Prop :=
  d ∣ a ∧ d ∣ l ∧ ∀ h : Poly4, h ∣ a → h ∣ l → h ∣ d

def claim_1 : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s → Odd r → Odd s →
    ∀ a l b : Poly4, genFour r a → genFour s b → a.Monic → b.Monic →
    freeAt r s a l b → ∀ d : Poly4, d.Monic → gcdFour a l d →
      let W := vectors4 r s a l b
      let L := Prod.fst '' W
      let R := Prod.snd '' W
      let Wd := dual4 W
      let h : ℤ := a.natDegree
      let j : ℤ := b.natDegree
      let ε : ℤ := h - d.natDegree
      (L.ncard : ℚ) = (4:ℚ)^((r:ℤ)-h+ε) ∧ (R.ncard : ℚ) = (4:ℚ)^((s:ℤ)-j) ∧
      ((orth4 L).ncard : ℚ) = (4:ℚ)^(h-ε) ∧ ((orth4 R).ncard : ℚ) = (4:ℚ)^j ∧
      ((Prod.fst '' Wd).ncard : ℚ) = (4:ℚ)^h ∧
      ((Prod.snd '' Wd).ncard : ℚ) = (4:ℚ)^(j+ε)

end Audit.A10098s4
