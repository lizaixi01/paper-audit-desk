import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10323s3

def isNumericalSemigroup (Λ : Set ℕ) : Prop :=
  0 ∈ Λ ∧
    (∀ a b : ℕ, a ∈ Λ → b ∈ Λ → a + b ∈ Λ) ∧
    Set.Finite ((Set.univ : Set ℕ) \ Λ)

noncomputable def genus (Λ : Set ℕ) : ℕ :=
  Nat.card {n : ℕ // n ∉ Λ}

def isMinimalGenerator (Λ : Set ℕ) (x : ℕ) : Prop :=
  x ∈ Λ ∧ x ≠ 0 ∧
    ∀ a b : ℕ,
      a ∈ Λ → b ∈ Λ → a ≠ 0 → b ≠ 0 → a + b ≠ x

def isEffectiveGenerator (Λ : Set ℕ) (x : ℕ) : Prop :=
  isMinimalGenerator Λ x ∧
    ∀ y : ℕ, y ∉ Λ → y < x

noncomputable def efficacy (Λ : Set ℕ) : ℕ :=
  Nat.card {x : ℕ // isEffectiveGenerator Λ x}

def stronglyDescended (Λ' : Set ℕ) : Prop :=
  (isNumericalSemigroup Λ' ∧ genus Λ' = 0) ∨
    ∃ (Λ : Set ℕ) (x : ℕ),
      isNumericalSemigroup Λ ∧
        isNumericalSemigroup Λ' ∧
        isEffectiveGenerator Λ x ∧
        Λ' = Λ \ {x} ∧
        ¬ (∀ y : ℕ, isEffectiveGenerator Λ' y → isEffectiveGenerator Λ y)

noncomputable def semigroupCount (g h : ℕ) : ℕ :=
  Nat.card
    {Λ : Set ℕ //
      stronglyDescended Λ ∧
        genus Λ = g ∧
        efficacy Λ = h}

noncomputable def MZ (g h : ℤ) : ℕ :=
  if (0 ≤ g ∧ 0 ≤ h) then
    semigroupCount g.toNat h.toNat
  else
    0

def claim_1 : Prop :=
  ∀ g h : ℕ,
    (g : ℤ) < 2 * (h : ℤ) →
      MZ (g : ℤ) (h : ℤ) =
        MZ (2 * (g : ℤ) - 2 * (h : ℤ) + 1) ((g : ℤ) - (h : ℤ) + 1)

end Audit.A10323s3
