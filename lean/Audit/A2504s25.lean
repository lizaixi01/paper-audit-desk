import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s25

open Polynomial
abbrev R39 := (Polynomial (ZMod 4) ⧸ Ideal.span ({X ^ 3 - 1} : Set (Polynomial (ZMod 4)))) × (Polynomial (ZMod 4) ⧸ Ideal.span ({X ^ 9 - 1} : Set (Polynomial (ZMod 4))))
noncomputable def recip (f : Polynomial (ZMod 4)) : Polynomial (ZMod 4) := Polynomial.reverse f
noncomputable def mkPair (a b : Polynomial (ZMod 4)) : R39 := (Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ b)
noncomputable def shiftPair (i : ℕ) (a b : Polynomial (ZMod 4)) : R39 := mkPair (X ^ i * a) (X ^ i * b)
noncomputable def genSet (a b : Polynomial (ZMod 4)) (n : ℕ) : Set R39 := ⋃ i ∈ Set.Icc 0 n, {shiftPair i a b}
noncomputable def C39 : Submodule (ZMod 4) R39 := Submodule.span (ZMod 4) (genSet (X ^ 2 + X + 1) 0 0 ∪ genSet (X + 1) (X ^ 6 + X ^ 3 + 1) 2)
noncomputable def dual39 (hl h2 : Polynomial (ZMod 4)) : Submodule (ZMod 4) R39 := Submodule.span (ZMod 4) (genSet hl h2 7)
noncomputable def claim_1 : Prop :=
  (X ^ 2 + X + 1 : Polynomial (ZMod 4)) = X ^ 2 + X + 1 ∧
  (X + 1 : Polynomial (ZMod 4)) = X + 1 ∧
  (X ^ 6 + X ^ 3 + 1 : Polynomial (ZMod 4)) = X ^ 6 + X ^ 3 + 1 ∧
  genSet (X ^ 2 + X + 1) 0 0 = {mkPair (X ^ 2 + X + 1) 0} ∧
  genSet (X + 1) (X ^ 6 + X ^ 3 + 1) 2 = ⋃ i ∈ Set.Icc 0 2, {shiftPair i (X + 1) (X ^ 6 + X ^ 3 + 1)} ∧
  Nat.card C39 = 4 ^ 4 ∧
  Module.Free (ZMod 4) C39 ∧
  ∃ hatF1 hatF2 hatl nu A : Polynomial (ZMod 4),
    recip hatF1 = X ^ 3 - 1 ∧
    Ideal.Quotient.mk (Ideal.span ({X ^ 3 - 1} : Set (Polynomial (ZMod 4)))) (recip hatF1) = 0 ∧
    recip hatF2 = X + 3 ∧
    Ideal.Quotient.mk (Ideal.span ({X ^ 9 - 1} : Set (Polynomial (ZMod 4)))) (recip hatF2) = Ideal.Quotient.mk _ (X + 3) ∧
    (X ^ 6 + X ^ 3 + 1 : Polynomial (ZMod 4)) * (X ^ 2 + X + 1) * (X + 3) = X ^ 9 - 1 ∧
    hatF2 = 3 * X + 1 ∧
    A = X + 1 ∧
    recip A = X + 1 ∧
    (X ^ 2 + X + 1 : Polynomial (ZMod 4)) ∣ ((X + 1) * (3 * X) - 1) ∧
    nu = 3 * X ^ (9 - 6 + 1) * X ∧
    nu = 3 * X ^ 5 ∧
    (X ^ 2 + X + 1 : Polynomial (ZMod 4)) ∣ (nu - (X + 1)) ∧
    recip hatl = X ^ 2 - 1 ∧
    (X ^ 2 + X + 1 : Polynomial (ZMod 4)) * (X ^ 2 - 1) = (X ^ 3 - 1) * (X + 1) ∧
    hatl = 3 * X ^ 2 + 1 ∧
    dual39 hatl hatF2 = Submodule.span (ZMod 4) (genSet (3 * X ^ 2 + 1) (3 * X + 1) 7) ∧
    dual39 hatl hatF2 = Submodule.span (ZMod 4) (genSet (X ^ 2 - 1) (X - 1) 7) ∧
    genSet (X ^ 2 - 1) (X - 1) 7 = ⋃ i ∈ Set.Icc 0 7, {shiftPair i (X ^ 2 - 1) (X - 1)} ∧
    Nat.card (dual39 hatl hatF2) = 4 ^ 8

end Audit.A2504s25
