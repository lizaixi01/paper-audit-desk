import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace Audit.A2407

open Finset
open scoped BigOperators

noncomputable def term (x : ℂ) (a i : Nat) : ℂ :=
  x^(i+1) / (((i:ℂ)+1)^a)

noncomputable def H (x : ℂ) (a n : Nat) : ℂ :=
  ∑ i ∈ range n, term x a i

noncomputable def Htwo (x y : ℂ) (a b n : Nat) : ℂ :=
  ∑ i ∈ range n, term x a i * H y b (i+1)

def claim_2 : Prop :=
  ∀ (x y : ℂ) (a b n : Nat), 0 < a → 0 < b → 0 < n →
    H x a n * H y b n = Htwo x y a b n + Htwo y x b a n - H (x*y) (a+b) n

end Audit.A2407
