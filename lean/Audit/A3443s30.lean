import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s30

def codeLength : ℕ := 1441729016604299000588186

def codeDimension : ℕ := 55

def codeDistance : ℕ := 961152677733830625644778

structure CyclicCode where
  carrier : Submodule (ZMod 3) (Fin codeLength → ZMod 3)
  finiteCarrier : Finite carrier
  cyclic : ∀ c ∈ carrier, ∀ i : Fin codeLength,
    (fun j => c ⟨(i.val + j.val + 1) % codeLength, Nat.mod_lt _ (by decide)⟩) ∈ carrier

def CyclicCode.weight (C : CyclicCode) (c : Fin codeLength → ZMod 3) : ℕ :=
  (Finset.univ.filter fun i => c i ≠ 0).card

noncomputable def CyclicCode.weightEnumerator (C : CyclicCode) : Polynomial ℤ := by
  letI : Finite C.carrier := C.finiteCarrier
  letI : Fintype C.carrier := Fintype.ofFinite C.carrier
  exact ∑ c : C.carrier, (Polynomial.X : Polynomial ℤ) ^ C.weight c.val

def CyclicCode.hasDimension (C : CyclicCode) (k : ℕ) : Prop :=
  Module.finrank (ZMod 3) C.carrier = k

def CyclicCode.hasDistance (C : CyclicCode) (d : ℕ) : Prop :=
  (∃ c ∈ C.carrier, c ≠ 0 ∧ C.weight c = d) ∧
  (∀ c ∈ C.carrier, c ≠ 0 → d ≤ C.weight c)

noncomputable def printedEnumerator : Polynomial ℤ :=
  1
  + 6 * Polynomial.X ^ 961152677733830625644778
  + 55 * Polynomial.X ^ 961152677735964537698190
  + 55 * Polynomial.X ^ 961152677736445713945528
  + 5 * Polynomial.X ^ 961152677738914357301436

noncomputable def claim_1 : Prop :=
  ∃ C : CyclicCode,
    C.hasDimension codeDimension ∧
    C.hasDistance codeDistance ∧
    C.weightEnumerator = printedEnumerator

end Audit.A3443s30
