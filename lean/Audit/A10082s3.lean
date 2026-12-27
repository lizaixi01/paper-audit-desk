import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10082s3

open Polynomial
abbrev P4 := Polynomial (ZMod 4)
noncomputable def cycle4 (n : ℕ) : P4 := X^n - 1
abbrev OneRing4 (n : ℕ) := P4 ⧸ Ideal.span ({cycle4 n} : Set P4)
abbrev Grid4 (r s : ℕ) := OneRing4 r × OneRing4 s

noncomputable def pair4 (r s : ℕ) (a b : P4) : Grid4 r s :=
  (Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b)

def genCode4 (r s : ℕ) (a l b : P4) : Set (Grid4 r s) :=
  {w | ∃ u v : P4, w = pair4 r s (u*a+v*l) (v*b)}

def orbit4 (r s : ℕ) (a b : P4) (n : ℕ) : Set (Grid4 r s) :=
  {w | ∃ i : ℕ, i < n ∧ w = pair4 r s (X^i*a) (X^i*b)}

def minGen4 {r s : ℕ} (G W : Set (Grid4 r s)) : Prop :=
  (Submodule.span (ZMod 4) G : Set (Grid4 r s)) = W ∧
    ∀ g ∈ G, g ∉ Submodule.span (ZMod 4) (G \ {g})

noncomputable def shiftsPair4 (r s : ℕ) (f g h : P4) : Set (Grid4 r s) :=
  orbit4 r s (f+2*g) 0 (r-f.natDegree) ∪
  orbit4 r s (2*h*g) 0 (f.natDegree-g.natDegree)

noncomputable def shiftsMixed4 (r s : ℕ) (l f g h : P4) : Set (Grid4 r s) :=
  orbit4 r s l (f+2*g) (s-f.natDegree) ∪
  orbit4 r s (h*l) (2*h*g) (f.natDegree-g.natDegree)

def claim_1 : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s → Odd r → Odd s →
  ∀ f₁ g₁ h₁ f₂ g₂ h₂ l q : P4, g₁ ∣ f₁ → f₁*h₁ = cycle4 r →
    g₂ ∣ f₂ → f₂*h₂ = cycle4 s → g₂*q = cycle4 s →
    l.degree < (f₁+2*g₁).degree → f₁+2*g₁ ∣ q*l →
    let W := genCode4 r s (f₁+2*g₁) l (f₂+2*g₂)
    minGen4 (shiftsPair4 r s f₁ g₁ h₁ ∪ shiftsMixed4 r s l f₂ g₂ h₂) W ∧
    (W.ncard : ℚ) =
      (4:ℚ)^((r:ℤ)+s-f₁.natDegree-f₂.natDegree) *
      (2:ℚ)^((f₁.natDegree:ℤ)+f₂.natDegree-g₁.natDegree-g₂.natDegree)

end Audit.A10082s3
