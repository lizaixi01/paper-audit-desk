import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s11

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

noncomputable def cw39 (π : GaloisField 3 5) (a b : GaloisField 3 5) : Fin 242 → ZMod 3 :=
  fun t => Algebra.trace (ZMod 3) (GaloisField 3 5)
    (a * (-π) ^ (t : ℕ) + b * π ^ (41 * (t : ℕ)))

noncomputable def code39 (π : GaloisField 3 5) : Set (Fin 242 → ZMod 3) :=
  Set.range (fun ab : GaloisField 3 5 × GaloisField 3 5 => cw39 π ab.1 ab.2)

noncomputable def wt39 (c : Fin 242 → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

noncomputable def weightEnum39 (S : Set (Fin 242 → ZMod 3)) : Polynomial ℤ :=
  ∑ i ∈ Finset.range 243,
    Polynomial.C (({c | c ∈ S ∧ wt39 c = i}).ncard : ℤ) * Polynomial.X ^ i

def claim_1 : Prop :=
  ∀ π : GaloisField 3 5, IsPrimitiveRoot π 242 →
    ∃ C : Submodule (ZMod 3) (Fin 242 → ZMod 3),
      (C : Set (Fin 242 → ZMod 3)) = code39 π ∧
      Module.finrank (ZMod 3) C = 6 ∧
      (∀ c ∈ C, c ≠ 0 → 153 ≤ wt39 c) ∧
      (∃ c ∈ C, wt39 c = 153) ∧
      weightEnum39 (C : Set (Fin 242 → ZMod 3)) =
        1 + Polynomial.C (21780 ^ 153)
          + Polynomial.C 19844 * Polynomial.X ^ 162
          + Polynomial.C 17424 * Polynomial.X ^ 171

end Audit.A3473s11
