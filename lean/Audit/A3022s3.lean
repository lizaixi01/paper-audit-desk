import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3022s3

open CategoryTheory Abelian
open scoped BigOperators nonZeroDivisors

def integralOverIdeal {R : Type} [CommRing R] (I : Ideal R) (x : R) : Prop :=
  ∃ (n : ℕ) (c : Fin n → R), 0 < n ∧
    (∀ i : Fin n, c i ∈ I ^ (n - i.val)) ∧
    x ^ n + (∑ i : Fin n, c i * x ^ i.val) = 0

noncomputable def quotientLength {R : Type} [CommRing R] (I : Ideal R) : ℕ∞ :=
  Module.length R (R ⧸ I)

def firstHilbertCoefficient {R : Type} [CommRing R] (I : Ideal R) (e₁ : ℤ) : Prop :=
  ∃ e₀ : ℤ, 0 < e₀ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let len := quotientLength (I ^ (n+1))
    len ≠ ⊤ ∧ (len.toNat : ℤ) = e₀ * (n+1) - e₁

set_option maxHeartbeats 100000 in
noncomputable def cohenMacaulayTypeLength (R : Type) [CommRing R] [IsLocalRing R] : ℕ∞ :=
  Module.length R
    (Ext (ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) (ModuleCat.of R R) 1)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    ringKrullDim R = 1 →
    (∃ x ∈ IsLocalRing.maximalIdeal R, x ∈ R⁰) →
    let m := IsLocalRing.maximalIdeal R
    (∀ (I J : Ideal R) (a : R),
      I.radical = m → J.radical = m → a ∈ I →
      (∃ n : ℕ, I^(n+1) = Ideal.span {a} * I^n) →
      I ≤ J → (∀ x ∈ J, integralOverIdeal I x) →
      ∃ eI eJ : ℤ, firstHilbertCoefficient I eI ∧ firstHilbertCoefficient J eJ ∧ eI ≤ eJ) ∧
    (¬ (∃ (_ : IsDomain R), IsDiscreteValuationRing R) →
      ∀ a : R, (Ideal.span {a}).radical = m →
        let Q := Ideal.span {a}
        let colonIdeal := Q.colon (m : Set R)
        let typeLength := cohenMacaulayTypeLength R
        typeLength ≠ ⊤ ∧ firstHilbertCoefficient colonIdeal (typeLength.toNat : ℤ))

end Audit.A3022s3
