import Mathlib

set_option autoImplicit false

namespace Audit.A2504s25

open Polynomial
abbrev V39 : Type := (Fin 3 → ZMod 4) × (Fin 9 → ZMod 4)
noncomputable def pF1 : Polynomial (ZMod 4) := X ^ 2 + X + 1
noncomputable def pl : Polynomial (ZMod 4) := X + 1
noncomputable def pF2 : Polynomial (ZMod 4) := X ^ 6 + X ^ 3 + 1
noncomputable def pHatL : Polynomial (ZMod 4) := C (3 : ZMod 4) * X ^ 2 + 1
noncomputable def pHatF2 : Polynomial (ZMod 4) := C (3 : ZMod 4) * X + 1
noncomputable def pD1 : Polynomial (ZMod 4) := X ^ 2 - 1
noncomputable def pD2 : Polynomial (ZMod 4) := X - 1
noncomputable def vec3 (p : Polynomial (ZMod 4)) : Fin 3 → ZMod 4 := fun i => (p.modByMonic (X ^ 3 - 1)).coeff i.val
noncomputable def vec9 (p : Polynomial (ZMod 4)) : Fin 9 → ZMod 4 := fun i => (p.modByMonic (X ^ 9 - 1)).coeff i.val
noncomputable def pairVec (p q : Polynomial (ZMod 4)) : V39 := (vec3 p, vec9 q)
noncomputable def shiftPair (i : ℕ) (p q : Polynomial (ZMod 4)) : V39 := pairVec (X ^ i * p) (X ^ i * q)
noncomputable def dotProd (a b : V39) : ZMod 4 := Finset.sum Finset.univ (fun i : Fin 3 => a.1 i * b.1 i) + Finset.sum Finset.univ (fun j : Fin 9 => a.2 j * b.2 j)
noncomputable def Ccode : Submodule (ZMod 4) V39 := Submodule.span (ZMod 4) {e | ∃ i : ℕ, e = shiftPair i pF1 0 ∨ e = shiftPair i pl pF2}
noncomputable def Dcode : Submodule (ZMod 4) V39 := Submodule.span (ZMod 4) {e | ∃ i : ℕ, e = shiftPair i pD1 pD2}
noncomputable def DaltCode : Submodule (ZMod 4) V39 := Submodule.span (ZMod 4) {e | ∃ i : ℕ, e = shiftPair i pHatL pHatF2}
noncomputable def S1set : Set V39 := {shiftPair 0 pF1 0}
noncomputable def S3Cset : Set V39 := (fun i : ℕ => shiftPair i pl pF2) '' {i : ℕ | i < 3}
noncomputable def Sdualset : Set V39 := (fun i : ℕ => shiftPair i pD1 pD2) '' {i : ℕ | i < 8}
noncomputable def mkQ3 (p : Polynomial (ZMod 4)) : Polynomial (ZMod 4) ⧸ Ideal.span {(X ^ 3 - 1 : Polynomial (ZMod 4))} := Ideal.Quotient.mk _ p
noncomputable def mkQ9 (p : Polynomial (ZMod 4)) : Polynomial (ZMod 4) ⧸ Ideal.span {(X ^ 9 - 1 : Polynomial (ZMod 4))} := Ideal.Quotient.mk _ p
noncomputable def claim_1 : Prop :=
  Odd 3 ∧ Odd 9 ∧
  pF1 = X ^ 2 + X + 1 ∧ pl = X + 1 ∧ pF2 = X ^ 6 + X ^ 3 + 1 ∧
  Polynomial.natDegree pF1 = 2 ∧ Polynomial.natDegree pF2 = 6 ∧ Polynomial.natDegree pl = 1 ∧
  Monic pF1 ∧ Monic pF2 ∧ Monic pl ∧
  pF1 ∣ (X ^ 3 - 1 : Polynomial (ZMod 4)) ∧ pF2 ∣ (X ^ 9 - 1 : Polynomial (ZMod 4)) ∧
  Module.Free (ZMod 4) ↥Ccode ∧
  (∀ p q : Polynomial (ZMod 4), pairVec p q ∈ Ccode → pairVec (X * p) (X * q) ∈ Ccode) ∧
  S1set = {pairVec (X ^ 2 + X + 1) 0} ∧
  S3Cset = (fun i : ℕ => shiftPair i (X + 1) (X ^ 6 + X ^ 3 + 1)) '' {i : ℕ | i < 3} ∧
  Submodule.span (ZMod 4) (S1set ∪ S3Cset) = Ccode ∧
  Nat.card ↥Ccode = 4 ^ 4 ∧
  (∀ d : Polynomial (ZMod 4), d ∣ pF1 → d ∣ pl → d ∣ 1) ∧
  mkQ3 (X ^ 3 - 1 : Polynomial (ZMod 4)) = 0 ∧
  pF2 * pF1 * (X + C (3 : ZMod 4)) = X ^ 9 - 1 ∧
  (∃ hatF1 hatl hatF2 nu A q : Polynomial (ZMod 4),
    Monic hatF1 ∧ Monic hatF2 ∧
    Polynomial.natDegree hatF1 = 3 ∧ Polynomial.natDegree hatl = 2 ∧ Polynomial.natDegree hatF2 = 1 ∧
    hatF1 = X ^ 3 - 1 ∧ Polynomial.reverse hatF1 = 1 - X ^ 3 ∧ mkQ3 (Polynomial.reverse hatF1) = 0 ∧
    hatF2 = C (3 : ZMod 4) * X + 1 ∧ Polynomial.reverse hatF2 = X + C (3 : ZMod 4) ∧ mkQ9 (Polynomial.reverse hatF2) = mkQ9 (X + C (3 : ZMod 4)) ∧
    hatl = C (3 : ZMod 4) * X ^ 2 + 1 ∧ Polynomial.reverse hatl = X ^ 2 - 1 ∧
    Polynomial.reverse hatl * pF1 = (X ^ 3 - 1) * (X + 1) ∧
    A = X + 1 ∧ Polynomial.reverse A = X + 1 ∧ Polynomial.reverse A * (C (3 : ZMod 4) * X) = 1 + C (3 : ZMod 4) * pF1 ∧
    nu = X + 1 ∧ C (3 : ZMod 4) * X ^ (9 - 6 + 1) * X = C (3 : ZMod 4) * X ^ 5 ∧ C (3 : ZMod 4) * X ^ (9 - 6 + 1) * X = nu + pF1 * q ∧
    Polynomial.reverse hatl * pF1 = nu * (X ^ 3 - 1) ∧
    Submodule.span (ZMod 4) {e | ∃ i : ℕ, e = shiftPair i hatl hatF2} = DaltCode) ∧
  (∀ c' : V39, (∀ c : V39, c ∈ Ccode → dotProd c c' = 0) ↔ c' ∈ Dcode) ∧
  Dcode = DaltCode ∧
  Sdualset = (fun i : ℕ => shiftPair i (X ^ 2 - 1) (X - 1)) '' {i : ℕ | i < 8} ∧
  Submodule.span (ZMod 4) Sdualset = Dcode ∧
  Nat.card ↥Dcode = 4 ^ 8

end Audit.A2504s25
