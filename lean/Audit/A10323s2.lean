import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10323s2

def IsNumericalSemigroup (L : Set ℤ) : Prop :=
  (∀ z : ℤ, z ∈ L → 0 ≤ z) ∧
  0 ∈ L ∧
  (∀ a b : ℤ, a ∈ L → b ∈ L → a + b ∈ L) ∧
  ({z : ℤ | 0 ≤ z ∧ z ∉ L}).Finite

noncomputable def genus (L : Set ℤ) : ℕ :=
  Set.ncard {z : ℤ | 0 ≤ z ∧ z ∉ L}

noncomputable def multiplicity (L : Set ℤ) : ℤ :=
  sInf {z : ℤ | z ∈ L ∧ 0 < z}

noncomputable def frobenius (L : Set ℤ) : ℤ :=
  sSup {z : ℤ | 0 ≤ z ∧ z ∉ L}

def IsMinimalGenerator (L : Set ℤ) (x : ℤ) : Prop :=
  x ∈ L ∧ x ≠ 0 ∧
    ¬ ∃ a b : ℤ, a ∈ L ∧ b ∈ L ∧ a ≠ 0 ∧ b ≠ 0 ∧ a + b = x

def IsEffectiveGenerator (L : Set ℤ) (x : ℤ) : Prop :=
  IsMinimalGenerator L x ∧ frobenius L < x

noncomputable def efficacy (L : Set ℤ) : ℤ :=
  (Set.ncard {x : ℤ | IsEffectiveGenerator L x} : ℤ)

def tau (L : Set ℤ) (Δ : ℤ) : Set ℤ :=
  {z : ℤ | z = 0 ∨ ∃ x : ℤ, x ∈ L ∧ x ≠ 0 ∧ z = x + Δ}

def Descends (child parent : Set ℤ) : Prop :=
  IsNumericalSemigroup child ∧
  IsNumericalSemigroup parent ∧
  ∃ lam : ℤ, IsEffectiveGenerator parent lam ∧ child = parent \ {lam}

def StrongDescent (child parent : Set ℤ) : Prop :=
  Descends child parent ∧
    ¬ (∀ x : ℤ, IsEffectiveGenerator child x → IsEffectiveGenerator parent x)

def StronglyDescended (L : Set ℤ) : Prop :=
  IsNumericalSemigroup L ∧
    (genus L = 0 ∨ ∃ parent : Set ℤ, StrongDescent L parent)

def claim_1 : Prop :=
  ∀ (L : Set ℤ) (Δ : ℤ),
    IsNumericalSemigroup L →
    IsNumericalSemigroup (tau L Δ) →
    frobenius L < 2 * multiplicity L →
    frobenius (tau L Δ) < 2 * multiplicity (tau L Δ) →
    (StronglyDescended L ↔ StronglyDescended (tau L Δ)) ∧
      multiplicity L - efficacy L =
        multiplicity (tau L Δ) - efficacy (tau L Δ)

end Audit.A10323s2
