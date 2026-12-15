import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s20

def hammingWeight2186 (v : Fin 2186 → ZMod 3) : Nat :=
  (Finset.univ.filter (fun i : Fin 2186 => v i ≠ 0)).card

def rotate2186 (v : Fin 2186 → ZMod 3) : Fin 2186 → ZMod 3 :=
  fun i => v ⟨(i.val + 2185) % 2186, Nat.mod_lt _ (by norm_num)⟩

structure Code2186 where
  carrier : Submodule (ZMod 3) (Fin 2186 → ZMod 3)
  dimension : Nat
  minimumDistance : Nat
  generatorPolynomial : Polynomial (ZMod 3)
  dimension_spec :
    Module.finrank (ZMod 3) carrier = dimension
  min_distance_spec :
    (∃ x ∈ carrier, x ≠ 0 ∧ hammingWeight2186 x = minimumDistance) ∧
    (∀ x ∈ carrier, x ≠ 0 → minimumDistance ≤ hammingWeight2186 x)
  cyclic :
    ∀ v ∈ carrier, rotate2186 v ∈ carrier

def optimal2186 (C : Code2186) : Prop :=
  ∀ D : Submodule (ZMod 3) (Fin 2186 → ZMod 3),
    Module.finrank (ZMod 3) D = C.dimension →
    ∃ x ∈ D, x ≠ 0 ∧ hammingWeight2186 x ≤ C.minimumDistance

noncomputable def generatorPolynomial2186 : Polynomial (ZMod 3) :=
  Polynomial.X ^ 14 + 2 * Polynomial.X ^ 13 + Polynomial.X ^ 11 +
    2 * Polynomial.X ^ 10 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + 2

def claim_1 : Prop :=
  Nat.Prime 3 ∧
  0 < 7 ∧
  0 < 6 ∧
  Nat.gcd 7 6 = 1 ∧
  Odd (7 / Nat.gcd 7 6) ∧
  3 ≤ 7 / Nat.gcd 7 6 ∧
  Even 6 ∧
  Odd (Nat.gcd 7 6) ∧
  ∃ C : Code2186,
    C.dimension = 14 ∧
    C.minimumDistance = 4 ∧
    C.generatorPolynomial = generatorPolynomial2186 ∧
    optimal2186 C

end Audit.A3473s20
