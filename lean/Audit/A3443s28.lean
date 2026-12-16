import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s28

structure CodeDescriptor where
  fieldOrder : ℕ
  length : ℕ
  dimension : ℕ
  minimumDistance : ℕ
  isCyclic : Bool
  weightEnumerator : ℕ → ℕ

def C (r N q m : ℕ) : CodeDescriptor :=
  let lowerWeight := (q - 1) * (r - Nat.sqrt r) / (N * q)
  let upperWeight := (q - 1) * (r + Nat.sqrt r) / (N * q)
  { fieldOrder := q
    length := (q ^ m - 1) / N
    dimension := m
    minimumDistance := lowerWeight
    isCyclic := true
    weightEnumerator := fun i =>
      if i = 0 then 1
      else if i = lowerWeight then (r - 1) / 2
      else if i = upperWeight then (r - 1) / 2
      else 0 }

def claim_1 : Prop :=
  let q := 9
  let m := 2
  let p := 3
  let s := 2
  let r := q ^ m
  let N := q - 1
  let code := C r N q m
  Nat.Prime p ∧
  0 < s ∧ q = p ^ s ∧
  0 < m ∧ r = q ^ m ∧
  0 < N ∧ N ∣ r - 1 ∧
  Nat.gcd ((r - 1) / (q - 1)) N = 2 ∧
  code.fieldOrder = 9 ∧
  code.length = 10 ∧
  code.dimension = 2 ∧
  code.minimumDistance = 8 ∧
  code.isCyclic = true ∧
  (∀ i, code.weightEnumerator i =
    if i = 0 then 1
    else if i = 8 then 40
    else if i = 10 then 40
    else 0)

end Audit.A3443s28
