import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3022s1

def CohenMacaulayDimOne (R : Type) [CommRing R] [IsLocalRing R] : Prop :=
  ringKrullDim R = 1 ∧ ∃ a ∈ IsLocalRing.maximalIdeal R, a ∈ nonZeroDivisors R

abbrev TotQR (R : Type) [CommRing R] : Type := Localization (nonZeroDivisors R)

noncomputable def lenQuot {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (p q : Submodule R M) : ℤ :=
  (((Nat.card (↥p ⧸ (q.comap (Submodule.subtype p)))) : ℕ) : ℤ)

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherian R R]
    (m : Ideal R), m = IsLocalRing.maximalIdeal R → CohenMacaulayDimOne R →
    ∀ (I : Ideal R), I.IsPrimary → I.radical = m →
    ∀ (a : R), a ∈ I → a ∈ nonZeroDivisors R →
    ∀ (r : ℕ), I ^ (r + 1) = Ideal.span {a} * I ^ r →
      (∀ k : ℕ, I ^ (k + 1) = Ideal.span {a} * I ^ k → r ≤ k) →
    ∀ (e0 e1 : ℤ),
      (∀ᶠ n : ℕ in Filter.atTop,
        lenQuot (R := R) (⊤ : Ideal R) (I ^ (n + 1)) = e0 * ((n : ℤ) + 1) - e1) →
      0 < e0 →
      ∃ u : TotQR R,
        algebraMap R (TotQR R) a * u = 1 ∧
        ∃ S : Subalgebra R (TotQR R),
          S = Algebra.adjoin R
            {y : TotQR R | ∃ x : R, x ∈ I ∧
              y = algebraMap R (TotQR R) x * u} ∧
          e0 = lenQuot (R := R) (⊤ : Ideal R) (Ideal.span {a}) ∧
          0 ≤ e1 ∧
          e1 = lenQuot (R := R) (I ^ r) ((Ideal.span {a}) ^ r) ∧
          e1 = lenQuot (R := R) S.toSubmodule
            (Submodule.map (Algebra.linearMap R (TotQR R)) ⊤) ∧
          e1 ≤ lenQuot (R := R)
            (integralClosure R (TotQR R)).toSubmodule
            (Submodule.map (Algebra.linearMap R (TotQR R)) ⊤)

end Audit.A3022s1
