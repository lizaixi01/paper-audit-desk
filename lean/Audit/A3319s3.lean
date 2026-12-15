import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3319s3

def inConvexPosition (X : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ X, p ∉ convexHull ℝ ((X.erase p : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))

def generalPosition (X : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, p ≠ q → p ≠ r → q ≠ r →
    ¬ Collinear ℝ ({p, q, r} : Set (ℝ × ℝ))

def isCup (X : Finset (ℝ × ℝ)) : Prop :=
  inConvexPosition X ∧
  ∃ a ∈ X, ∃ b ∈ X, a.1 < b.1 ∧
    (∀ p ∈ X, a.1 ≤ p.1 ∧ p.1 ≤ b.1) ∧
    (∀ p ∈ X, (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1) ≤ 0)

def isCap (X : Finset (ℝ × ℝ)) : Prop :=
  inConvexPosition X ∧
  ∃ a ∈ X, ∃ b ∈ X, a.1 < b.1 ∧
    (∀ p ∈ X, a.1 ≤ p.1 ∧ p.1 ≤ b.1) ∧
    (∀ p ∈ X, 0 ≤ (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1))

noncomputable def f (k ℓ : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ X : Finset (ℝ × ℝ), X.card = N → generalPosition X →
    (∃ Y : Finset (ℝ × ℝ), Y ⊆ X ∧ Y.card = k ∧ isCup Y) ∨
    (∃ Y : Finset (ℝ × ℝ), Y ⊆ X ∧ Y.card = ℓ ∧ isCap Y)}

def claim_1 : Prop :=
  ∀ k ℓ : ℕ, 3 ≤ k → 3 ≤ ℓ → f k ℓ = Nat.choose (k + ℓ - 4) (k - 2) + 1

end Audit.A3319s3
