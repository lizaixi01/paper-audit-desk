import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s12

instance factPrime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

def IsPrimitive125 (π : GaloisField 5 3) : Prop :=
  π ≠ 0 ∧ ∀ x : GaloisField 5 3, x ≠ 0 → ∃ i : ℕ, i < 125 ∧ π ^ i = x

noncomputable def cw124 (π a b : GaloisField 5 3) : Fin 124 → ZMod 5 :=
  fun t => Algebra.trace (ZMod 5) (GaloisField 5 3)
    (a * (-π) ^ t.val + b * π ^ (((5 ^ 2 + 1) / 2) * t.val))

def wt124 (v : Fin 124 → ZMod 5) : ℕ :=
  (Finset.univ.filter fun t => v t ≠ 0).card

noncomputable def freq124 (π : GaloisField 5 3) (i : ℕ) : ℕ :=
  Nat.card {c : Fin 124 → ZMod 5 // (∃ a b : GaloisField 5 3, c = cw124 π a b) ∧ wt124 c = i}

noncomputable def enumerator124 (π : GaloisField 5 3) : Polynomial ℤ :=
  1 + ∑ i ∈ Finset.Icc 1 124,
    Polynomial.C (freq124 π i : ℤ) * Polynomial.X ^ i

def claim_1 : Prop :=
  ∀ π : GaloisField 5 3, IsPrimitive125 π →
    ∃ S : Submodule (ZMod 5) (Fin 124 → ZMod 5),
      (∀ c : Fin 124 → ZMod 5, c ∈ S ↔ ∃ a b : GaloisField 5 3, c = cw124 π a b) ∧
      Module.finrank (ZMod 5) S = 6 ∧
      (∀ c : Fin 124 → ZMod 5, c ∈ S → c ≠ 0 → 90 ≤ wt124 c) ∧
      (∃ c : Fin 124 → ZMod 5, c ∈ S ∧ wt124 c = 90) ∧
      enumerator124 π =
        1 + 3720 ^ 90 + 9424 * Polynomial.X ^ 100 + 2480 * Polynomial.X ^ 110

end Audit.A3473s12
