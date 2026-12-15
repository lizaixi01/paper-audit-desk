import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s14

def wt728 (c : Fin 728 → ZMod 3) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

noncomputable def wtEnum728 (C : Submodule (ZMod 3) (Fin 728 → ZMod 3)) : Polynomial ℤ :=
  letI : DecidablePred (fun c => c ∈ C) := fun c => Classical.propDecidable (c ∈ C)
  ∑ c ∈ Finset.univ.filter (fun c => c ∈ C), Polynomial.X ^ (wt728 c)

def claim_1 : Prop :=
  ∀ p m k e s : ℕ,
    p = 3 → m = 6 → k = 2 →
    0 < m → 0 < k →
    e = Nat.gcd m k →
    s = m / e →
    Odd s → 3 ≤ s →
    Nat.Prime p → Odd p →
    p ^ m - 1 = 728 →
    ∃ C : Submodule (ZMod 3) (Fin 728 → ZMod 3),
      Module.finrank (ZMod 3) C = 12 ∧
      (∀ c ∈ C, c ≠ 0 → 432 ≤ wt728 c) ∧
      (∃ c ∈ C, c ≠ 0 ∧ wt728 c = 432) ∧
      wtEnum728 C =
        1 + 32760 ^ 432 + 472472 * Polynomial.X ^ 486 +
          26208 * Polynomial.X ^ 540

end Audit.A3473s14
