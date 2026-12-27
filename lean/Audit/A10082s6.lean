import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10082s6

open Polynomial
abbrev P4 := Polynomial (ZMod 4)
noncomputable def cycle4 (n : ℕ) : P4 := X^n - 1
abbrev OneRing4 (n : ℕ) := P4 ⧸ Ideal.span ({cycle4 n} : Set P4)
abbrev Grid4 (r s : ℕ) := OneRing4 r × OneRing4 s

noncomputable def pair4 (r s : ℕ) (a b : P4) : Grid4 r s :=
  (Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b)

def genCode4 (r s : ℕ) (a l b : P4) : Set (Grid4 r s) :=
  {w | ∃ u v : P4, w = pair4 r s (u*a+v*l) (v*b)}

def single4 (r s : ℕ) (a b : P4) : Set (Grid4 r s) :=
  {w | ∃ u : P4, w = pair4 r s (u*a) (u*b)}

def exactDeg4 {R : Type} [Semiring R] (a : Polynomial R) (k : ℤ) : Prop :=
  ∃ j : ℕ, (j : ℤ) = k ∧ a.degree = j

def binary4 (b : P4) (k : ℤ) : Prop :=
  ∃ u : Polynomial (ZMod 2), exactDeg4 u k ∧
    ∀ i : ℕ, b.coeff i = ((u.coeff i).val : ZMod 4)

def claim_1 : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s → Odd r → Odd s →
  (∀ f g h : P4, g ∣ f → f*h = cycle4 r →
    ∀ c ∈ single4 r s (f+2*g) 0, ∃ a b : P4,
      exactDeg4 a ((r:ℤ)-f.natDegree-1) ∧
      binary4 b ((f.natDegree:ℤ)-g.natDegree-1) ∧
      c = pair4 r s (a*(f+2*g)+b*(2*h*g)) 0) ∧
  (∀ l f g h q : P4, cycle4 r ∣ q*l → g ∣ f → f*h = cycle4 s → g*q = cycle4 s →
    ∀ c ∈ single4 r s l (f+2*g), ∃ a b : P4,
      exactDeg4 a ((s:ℤ)-f.natDegree-1) ∧
      binary4 b ((f.natDegree:ℤ)-g.natDegree-1) ∧
      c = pair4 r s (a*l+b*(h*l)) (a*(f+2*g)+b*(2*h*g))) ∧
  (∀ f₁ g₁ h₁ l f₂ g₂ h₂ q : P4,
    g₁ ∣ f₁ → f₁*h₁ = cycle4 r → l.degree < (f₁+2*g₁).degree →
    f₁+2*g₁ ∣ q*l → g₂ ∣ f₂ → f₂*h₂ = cycle4 s → g₂*q = cycle4 s →
    ∀ c ∈ genCode4 r s (f₁+2*g₁) l (f₂+2*g₂), ∃ a u b v : P4,
      exactDeg4 a ((r:ℤ)-f₁.natDegree-1) ∧
      exactDeg4 u ((s:ℤ)-f₂.natDegree-1) ∧
      binary4 b ((f₁.natDegree:ℤ)-g₁.natDegree-1) ∧
      binary4 v ((f₂.natDegree:ℤ)-g₂.natDegree-1) ∧
      c = pair4 r s (a*(f₁+2*g₁)+b*(2*h₁*g₁)+u*l+v*(h₂*l))
        (u*(f₂+2*g₂)+v*(2*h₂*g₂)))

end Audit.A10082s6
