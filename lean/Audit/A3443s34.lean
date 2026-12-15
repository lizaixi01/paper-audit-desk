import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s34

instance factPrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

noncomputable def tr343 (x : GaloisField 7 3) : ZMod 7 :=
  Algebra.trace (ZMod 7) (GaloisField 7 3) x

noncomputable def codeword343 (θ β : GaloisField 7 3) : Fin 57 → ZMod 7 :=
  fun i => tr343 (β * θ ^ i.val)

def hamWeight57 (v : Fin 57 → ZMod 7) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

noncomputable def weightCount343 (θ : GaloisField 7 3) (i : ℕ) : ℕ :=
  ({v : Fin 57 → ZMod 7 | (∃ β : GaloisField 7 3, v = codeword343 θ β) ∧ hamWeight57 v = i} : Set (Fin 57 → ZMod 7)).ncard

def claim_1 : Prop :=
  Nat.Prime 7 ∧
  7 = 7 ^ 1 ∧
  343 = 7 ^ 3 ∧
  6 ∣ 342 ∧
  342 / 6 = 57 ∧
  ∃ a : GaloisField 7 3,
    (∀ y : GaloisField 7 3, y ≠ 0 → ∃ k : ℕ, a ^ k = y) ∧
    ∃ S : Submodule (ZMod 7) (Fin 57 → ZMod 7),
      (∀ v : Fin 57 → ZMod 7, v ∈ S ↔ ∃ β : GaloisField 7 3, v = codeword343 (a ^ 6) β) ∧
      Module.finrank (ZMod 7) S = 3 ∧
      (∀ v : Fin 57 → ZMod 7, v ∈ S → v ≠ 0 → 45 ≤ hamWeight57 v) ∧
      (∃ v : Fin 57 → ZMod 7, v ∈ S ∧ hamWeight57 v = 45) ∧
      (∑ i ∈ Finset.range 58, Polynomial.C ((weightCount343 (a ^ 6) i : ℤ)) * Polynomial.X ^ i =
        1 + 114 * Polynomial.X ^ 45 + 114 * Polynomial.X ^ 48 + 114 * Polynomial.X ^ 54)

end Audit.A3443s34
