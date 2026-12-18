import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3807s45

open scoped Matrix Classical BigOperators
abbrev Bit := ZMod 2
abbrev Binary (n : ℕ) := Fin n → Bit
abbrev Reg (n : ℕ) := Fin (2^n)
abbrev Mat (n : ℕ) := Matrix (Reg n) (Reg n) ℂ
def binaryDot {n : ℕ} (a b : Binary n) : Bit := ∑ j, a j*b j

noncomputable def eta : ℂ := (1+Complex.I)/(Real.sqrt 2:ℝ)
noncomputable def coefficientField : Subalgebra ℚ ℂ := Algebra.adjoin ℚ ({eta}:Set ℂ)
def bits {n : ℕ} (x : Reg n) : Binary n := fun j => if x.val.testBit j.val then 1 else 0
noncomputable def sign (x : Bit) : ℂ := if x = 0 then 1 else -1
noncomputable def pauli {n : ℕ} (p : ℕ) (a b : Reg n) : Mat n :=
  fun x y => Complex.I^p*(if x.val ^^^ a.val = y.val then sign (binaryDot (bits b) (bits y)) else 0)
noncomputable def errorSet (n : ℕ) : Set (Mat n) :=
  {A | ∃ p a b, A = pauli p a b}

noncomputable def complexClifford (n : ℕ) : Set (Mat n) :=
  {U | U*Uᴴ = 1 ∧ (∀ i j, U i j ∈ coefficientField) ∧
    ∀ A, U*A*Uᴴ ∈ errorSet n ↔ A ∈ errorSet n}

noncomputable def realPauli {n : ℕ} (p : Bool) (u : Binary n × Binary n) :
    Matrix (Binary n) (Binary n) ℝ :=
  fun x y => (if p then -1 else 1) *
    if x+u.1 = y then (if binaryDot u.2 y = 0 then 1 else -1) else 0
noncomputable def realError (n : ℕ) : Subgroup (Matrix.unitaryGroup (Binary n) ℝ) :=
  Subgroup.closure {U | ∃ p : Bool, ∃ a : Binary n × Binary n, U.val = realPauli p a}
noncomputable def realClifford (n : ℕ) : Subgroup (Matrix.unitaryGroup (Binary n) ℝ) :=
  Subgroup.normalizer (realError n)

noncomputable def hadamardReal {n : ℕ} (i : Fin n) : Matrix (Binary n) (Binary n) ℝ :=
  fun x y => if ∀ j, j ≠ i → x j = y j then
    (if x i ≠ 0 ∧ y i ≠ 0 then -1 else 1)/Real.sqrt 2 else 0
noncomputable def hadamardComplex {n : ℕ} (i : Fin n) : Mat n :=
  fun x y => if ∀ j : Fin n, j ≠ i → x.val.testBit j.val = y.val.testBit j.val then
    ((Real.sqrt 2:ℝ):ℂ)⁻¹ * (if x.val.testBit i.val && y.val.testBit i.val then -1 else 1) else 0

def quadraticBinary {n : ℕ} (q : Binary n → Bit) : Prop :=
  q 0 = 0 ∧ ∃ B : Binary n →ₗ[Bit] (Binary n →ₗ[Bit] Bit),
    ∀ x y, q (x+y) = q x+q y+B x y
def quadratic4 {n : ℕ} (q : Binary n → ZMod 4) : Prop :=
  q 0 = 0 ∧ ∃ B : Binary n →ₗ[Bit] (Binary n →ₗ[Bit] Bit),
    ∀ x y, q (x+y) = q x+q y+((2*(B x y).val : ℕ):ZMod 4)

noncomputable def realGateSet (n : ℕ) : Set (Matrix.unitaryGroup (Binary n) ℝ) :=
  {U | U ∈ realError n ∨ (∃ i : Fin n, U.val = hadamardReal i) ∨
    ∃ q : Binary n → Bit, quadraticBinary q ∧
      U.val = Matrix.diagonal (fun x => (-1:ℝ)^(q x).val)}
noncomputable def complexGateSet (n : ℕ) : Set (Mat n) :=
  {U | U ∈ errorSet n ∨ (∃ i : Fin n, U = hadamardComplex i) ∨
    ∃ q : Binary n → ZMod 4, quadratic4 q ∧
      U = Matrix.diagonal (fun v => Complex.I^(q (bits v)).val)}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    realClifford n = Subgroup.closure (realGateSet n) ∧
    ∀ U : Mat n, U ∈ complexClifford n ↔
      ∃ V ∈ Subgroup.closure {V : (Mat n)ˣ | V.val ∈ complexGateSet n}, V.val = U

end Audit.A3807s45
