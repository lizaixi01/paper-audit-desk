import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10056s2

def kr (q m t x : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (t+1), (-1 : ℤ)^j * ((q:ℤ)-1)^(t-j) *
    (x.choose j : ℤ) * ((m-x).choose (t-j) : ℤ)

def claim_1 : Prop :=
  ∀ q m : ℕ, 0 < q → 0 < m →
    let a := (q:ℤ)-1
    (∀ t : ℕ, kr q m t 0 = a^t * (m.choose t : ℤ)) ∧
    (∀ t : ℕ, kr q m t 1 = a^t * ((m-1).choose t : ℤ) -
      (if t = 0 then 0 else a^(t-1) * ((m-1).choose (t-1) : ℤ))) ∧
    (∀ t : ℕ, kr q m t m = (-1 : ℤ)^t * (m.choose t : ℤ)) ∧
    (∀ x t : ℕ, x ≤ m → t ≤ m →
      a * ((m:ℤ)-x) * kr q m t (x+1) -
       ((x:ℤ) + a*((m:ℤ)-x) - (q:ℤ)*t) * kr q m t x +
        (x:ℤ) * kr q m t (x-1) = 0) ∧
    (∀ x t : ℕ, x ≤ m → t ≤ m →
      a^x * (m.choose x : ℤ) * kr q m t x =
      a^t * (m.choose t : ℤ) * kr q m x t)

end Audit.A10056s2
