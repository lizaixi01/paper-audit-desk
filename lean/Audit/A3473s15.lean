import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s15

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

noncomputable instance : Fintype (GaloisField 5 3) := Fintype.ofFinite _

def IsPrim (π : GaloisField 5 3) : Prop :=
  ∀ y : GaloisField 5 3, y ≠ 0 → ∃ n : ℕ, π ^ n = y

noncomputable def cval (π a b : GaloisField 5 3) (t : ℕ) : ZMod 5 :=
  Algebra.trace (ZMod 5) (GaloisField 5 3)
    (a * (-π) ^ t + b * π ^ (3 * t))

noncomputable def wt (π a b : GaloisField 5 3) : ℕ :=
  (Finset.univ.filter (fun t : Fin 124 => cval π a b t.val ≠ 0)).card

noncomputable def acount (π : GaloisField 5 3) (i : ℕ) : ℕ :=
  ((Finset.univ : Finset (GaloisField 5 3 × GaloisField 5 3)).filter
    (fun ab => wt π ab.1 ab.2 = i)).card

noncomputable def wenum (π : GaloisField 5 3) : Polynomial ℤ :=
  ∑ i ∈ Finset.range 125, Polynomial.C (acount π i : ℤ) * Polynomial.X ^ i

def claim_1 : Prop :=
  ∀ π : GaloisField 5 3, IsPrim π →
    wenum π =
        1 + (1860 ^ 80 : Polynomial ℤ) +
          12524 * Polynomial.X ^ 100 + 1240 * Polynomial.X ^ 120 ∧
      (Finset.univ : Finset (GaloisField 5 3 × GaloisField 5 3)).card = 5 ^ 6 ∧
      (∀ ab : GaloisField 5 3 × GaloisField 5 3, ab ≠ (0, 0) →
        80 ≤ wt π ab.1 ab.2) ∧
      (∃ ab : GaloisField 5 3 × GaloisField 5 3, ab ≠ (0, 0) ∧
        wt π ab.1 ab.2 = 80)

end Audit.A3473s15
