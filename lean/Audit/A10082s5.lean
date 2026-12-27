import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Rat.Cast.Order

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10082s5

open Polynomial
abbrev P4 := Polynomial (ZMod 4)
noncomputable def cycle4 (n : ℕ) : P4 := X^n - 1
abbrev OneRing4 (n : ℕ) := P4 ⧸ Ideal.span ({cycle4 n} : Set P4)
abbrev Grid4 (r s : ℕ) := OneRing4 r × OneRing4 s

noncomputable def pair4 (r s : ℕ) (a b : P4) : Grid4 r s :=
  (Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b)

def single4 (r s : ℕ) (a b : P4) : Set (Grid4 r s) :=
  {w | ∃ u : P4, w = pair4 r s (u*a) (u*b)}

def orbit4 (r s : ℕ) (a b : P4) (n : ℕ) : Set (Grid4 r s) :=
  {w | ∃ i : ℕ, i < n ∧ w = pair4 r s (X^i*a) (X^i*b)}

def minGen4 {r s : ℕ} (G W : Set (Grid4 r s)) : Prop :=
  (Submodule.span (ZMod 4) G : Set (Grid4 r s)) = W ∧
    ∀ g ∈ G, g ∉ Submodule.span (ZMod 4) (G \ {g})

noncomputable def shiftsMixed4 (r s : ℕ) (l f g h : P4) : Set (Grid4 r s) :=
  orbit4 r s l (f+2*g) (s-f.natDegree) ∪
  orbit4 r s (h*l) (2*h*g) (f.natDegree-g.natDegree)

def claim_1 : Prop :=
  ∀ r s : ℕ, 0 < r → 0 < s → Odd r → Odd s →
    ∀ l f g h q : P4, g ∣ f → f*h = cycle4 s → g*q = cycle4 s →
      cycle4 r ∣ q*l →
      let W := single4 r s l (f+2*g)
      minGen4 (shiftsMixed4 r s l f g h) W ∧
      (W.ncard : ℚ) =
        (4:ℚ)^((s:ℤ)-f.natDegree) * (2:ℚ)^((f.natDegree:ℤ)-g.natDegree)

end Audit.A10082s5
