import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10323s1

noncomputable def NumericalSemigroup (S : Set ℤ) : Prop :=
  (∀ x : ℤ, x ∈ S → 0 ≤ x) ∧
  0 ∈ S ∧
  (∀ x : ℤ, x ∈ S → ∀ y : ℤ, y ∈ S → x + y ∈ S) ∧
  Set.Finite {x : ℤ | 0 ≤ x ∧ x ∉ S}

noncomputable def frobeniusNumber (S : Set ℤ) : ℤ :=
  sSup {x : ℤ | 0 ≤ x ∧ x ∉ S}

noncomputable def multiplicity (S : Set ℤ) : ℤ :=
  sInf {x : ℤ | x ∈ S ∧ 0 < x}

noncomputable def genus (S : Set ℤ) : ℤ :=
  (Nat.card {x : ℤ // 0 ≤ x ∧ x ∉ S} : ℤ)

noncomputable def tau (S : Set ℤ) (Δ : ℤ) : Set ℤ :=
  {x : ℤ | x = 0 ∨ ∃ y : ℤ, y ∈ S ∧ y ≠ 0 ∧ x = y + Δ}

def claim_1 : Prop :=
  ∀ (Λ : Set ℤ) (Δ : ℤ),
    NumericalSemigroup Λ →
    NumericalSemigroup (tau Λ Δ) →
      frobeniusNumber (tau Λ Δ) = frobeniusNumber Λ + Δ ∧
      multiplicity (tau Λ Δ) = multiplicity Λ + Δ ∧
      genus (tau Λ Δ) = genus Λ + Δ

end Audit.A10323s1
