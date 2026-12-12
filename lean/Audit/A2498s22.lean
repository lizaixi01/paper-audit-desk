import Mathlib

set_option autoImplicit false

namespace Audit.A2498s22

abbrev V7 : Type := Fin 7 → ZMod 3

abbrev Idx7 : Type := {x : V7 // x ≠ 0}

def hw {ι : Type} [Fintype ι] (v : ι → ZMod 3) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

def supp {ι : Type} [Fintype ι] (v : ι → ZMod 3) : Finset ι :=
  Finset.univ.filter fun i => v i ≠ 0

def dot7 (v x : V7) : ZMod 3 :=
  ∑ i, v i * x i

def g72 (x : V7) : ZMod 3 :=
  if x ≠ 0 ∧ hw x ≤ 2 then 1 else 0

def cw (u : ZMod 3) (v : V7) : Idx7 → ZMod 3 :=
  fun x => u * g72 x.1 + dot7 v x.1

def codeSet7 : Set (Idx7 → ZMod 3) :=
  {c | ∃ u v, c = cw u v}

noncomputable def codeSub7 : Submodule (ZMod 3) (Idx7 → ZMod 3) :=
  Submodule.span (ZMod 3) codeSet7

noncomputable def codeFinset7 : Finset (Idx7 → ZMod 3) :=
  Finset.univ.image fun p : ZMod 3 × V7 => cw p.1 p.2

noncomputable def numWeight7 (i : ℕ) : ℕ :=
  (codeFinset7.filter fun c => hw c = i).card

noncomputable def weightEnum7 : Polynomial ℤ :=
  ∑ i ∈ Finset.range 2187, Polynomial.C (numWeight7 i : ℤ) * Polynomial.X ^ i

def IsMinWord7 (c : Idx7 → ZMod 3) : Prop :=
  c ∈ codeSet7 ∧ ∀ d ∈ codeSet7, supp d ⊆ supp c → ∃ a : ZMod 3, d = a • c

def IsMinCode7 : Prop :=
  ∀ c ∈ codeSet7, IsMinWord7 c

def claim_1 : Prop :=
  5 ≤ 7 ∧ 2 ≤ 2 ∧ 2 ≤ (7 - 1) / 2 ∧
  Fintype.card Idx7 = 2186 ∧
  Module.finrank (ZMod 3) codeSub7 = 8 ∧
  IsMinCode7 ∧
  (∀ c ∈ codeSet7, c ≠ 0 → 98 ≤ hw c) ∧
  (∃ c ∈ codeSet7, c ≠ 0 ∧ hw c = 98) ∧
  weightEnum7 =
    1 + 2 * Polynomial.X ^ 98 +
    (1344 : Polynomial ℤ) ^ 1451 +
    (1120 : Polynomial ℤ) ^ 1454 +
    (896 : Polynomial ℤ) ^ 1457 +
    2186 * Polynomial.X ^ 1458 +
    560 * Polynomial.X ^ 1466 +
    256 * Polynomial.X ^ 1472 +
    168 * Polynomial.X ^ 1487 +
    28 * Polynomial.X ^ 1517 ∧
  (∀ c ∈ codeSet7, hw c ≤ 1517) ∧
  (∃ c ∈ codeSet7, hw c = 1517) ∧
  (98 : ℚ) / 1517 < 2 / 3

end Audit.A2498s22
