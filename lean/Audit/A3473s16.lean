import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s16

def hammingDistance {p n : Nat} (x y : Fin n → ZMod p) : Nat :=
  ∑ i, if x i = y i then 0 else 1

def codeShift (p n : Nat) (hn : 0 < n) (x : Fin n → ZMod p) : Fin n → ZMod p :=
  fun i => if hi : i.val = 0 then x ⟨n - 1, by omega⟩ else x ⟨i.val - 1, by omega⟩

structure CyclicCode (p n : Nat) where
  length_positive : 0 < n
  carrier : Finset (Fin n → ZMod p)
  zero_member : (0 : Fin n → ZMod p) ∈ carrier
  addition_closed :
    ∀ x ∈ carrier, ∀ y ∈ carrier, x + y ∈ carrier
  scalar_closed :
    ∀ a : ZMod p, ∀ x ∈ carrier, a • x ∈ carrier
  cyclic :
    ∀ x ∈ carrier, codeShift p n length_positive x ∈ carrier
  dimension : Nat
  cardinality : carrier.card = p ^ dimension
  minimumDistance : Nat
  distance_lower_bound :
    ∀ x ∈ carrier, ∀ y ∈ carrier, x ≠ y →
      hammingDistance x y ≥ minimumDistance
  distance_attained :
    ∃ x ∈ carrier, ∃ y ∈ carrier, x ≠ y ∧
      hammingDistance x y = minimumDistance
  weightEnumerator : Polynomial Int

structure PaperSetup where
  p : Nat
  m : Nat
  k : Nat
  e : Nat
  s : Nat
  q : Nat
  p_prime : Nat.Prime p
  p_odd : p ≠ 2
  m_positive : 0 < m
  k_positive : 0 < k
  e_def : e = Nat.gcd m k
  s_def : s = m / e
  s_odd : Odd s
  s_at_least_three : 3 ≤ s
  q_def : q = p ^ e
  has_primitive_element : Prop
  has_fixed_nonsquare : Prop

def claim_1 : Prop :=
  ∃ S : PaperSetup, ∃ C : CyclicCode S.p (S.p ^ S.m - 1),
    S.p = 3 ∧
    S.m = 9 ∧
    S.k = 3 ∧
    S.e = 3 ∧
    S.s = 3 ∧
    S.q = 27 ∧
    S.p ^ S.m - 1 = 19682 ∧
    C.dimension = 18 ∧
    C.minimumDistance = 12879 ∧
    C.weightEnumerator =
      1 + (7439796 : Polynomial Int) ^ 12636 +
        (373072310 : Polynomial Int) * Polynomial.X ^ 13122 +
        (6908382 : Polynomial Int) * Polynomial.X ^ 13608

end Audit.A3473s16
