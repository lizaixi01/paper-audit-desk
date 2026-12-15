import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s20

abbrev K357 := GaloisField 3 7

noncomputable def trace357 (x : K357) : ZMod 3 :=
  Algebra.trace (ZMod 3) K357 x

noncomputable def codeword357 (pi : K357) (a b : K357) : Fin 2186 → ZMod 3 :=
  fun t => trace357 (a * (-pi) ^ t.val + b * pi ^ (((3 ^ 6 + 1) / 2) * t.val))

noncomputable def dual357 (pi : K357) : Set (Fin 2186 → ZMod 3) :=
  {v | ∀ a b : K357,
    Finset.sum Finset.univ (fun i => codeword357 pi a b i * v i) = 0}

noncomputable def weight357 (v : Fin 2186 → ZMod 3) : ℕ :=
  Finset.card (Finset.univ.filter (fun i => v i ≠ 0))

noncomputable def polyOfVec357 (v : Fin 2186 → ZMod 3) : Polynomial (ZMod 3) :=
  Finset.sum Finset.univ (fun i => Polynomial.C (v i) * Polynomial.X ^ i.val)

noncomputable def genPoly357 : Polynomial (ZMod 3) :=
  Polynomial.X ^ 14 + 2 * Polynomial.X ^ 13 + Polynomial.X ^ 11 +
    2 * Polynomial.X ^ 10 + Polynomial.X ^ 6 + Polynomial.X ^ 5 + 2

def claim_1 : Prop :=
  ∃ pi : K357,
    (∀ x : K357, x ≠ 0 → ∃ i : ℕ, pi ^ i = x) ∧
    ({v : Fin 2186 → ZMod 3 | genPoly357 ∣ polyOfVec357 v} = dual357 pi) ∧
    Nat.card (dual357 pi) = 3 ^ 14 ∧
    (∀ v ∈ dual357 pi, v ≠ 0 → 4 ≤ weight357 v) ∧
    (∃ v ∈ dual357 pi, v ≠ 0 ∧ weight357 v = 4) ∧
    ∀ D : Submodule (ZMod 3) (Fin 2186 → ZMod 3),
      Nat.card D = 3 ^ 14 →
      ∃ v ∈ D, v ≠ 0 ∧ weight357 v ≤ 4

end Audit.A3473s20
