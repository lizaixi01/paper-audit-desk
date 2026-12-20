import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2504s13

open scoped BigOperators

abbrev Cyclic (n : ℕ) := Polynomial (ZMod 4) ⧸ Ideal.span ({Polynomial.X^n-1} : Set (Polynomial (ZMod 4)))
abbrev PairCode (r s : ℕ) := Cyclic r × Cyclic s
noncomputable def residue (n : ℕ) (p : Polynomial (ZMod 4)) : Cyclic n :=
  Ideal.Quotient.mk (Ideal.span ({Polynomial.X^n-1} : Set (Polynomial (ZMod 4)))) p
noncomputable def word (r s : ℕ) (p q : Polynomial (ZMod 4)) : PairCode r s := (residue r p,residue s q)
noncomputable def generated (r s : ℕ) (p q : Polynomial (ZMod 4)) : Submodule (Polynomial (ZMod 4)) (PairCode r s) :=
  Submodule.span (Polynomial (ZMod 4)) {word r s p q}
def claim_1 : Prop :=
  let f : Polynomial (ZMod 4) := 1 + 2 * Polynomial.X + Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 6 + 3 * Polynomial.X ^ 8 + Polynomial.X ^ 9 + Polynomial.X ^ 10
  let C := generated 1 15 1 (f+2*f)
  let gens : Set (PairCode 1 15) := {v | ∃ j : Fin 5, v = ((Polynomial.X : Polynomial (ZMod 4))^j.val) • word 1 15 1 f}
  Submodule.span (ZMod 4) gens = C.restrictScalars (ZMod 4)

end Audit.A2504s13
