import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3319s11

def GenPos (pts : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ a ∈ pts, ∀ b ∈ pts, ∀ c ∈ pts, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear ℝ {a, b, c}

def ConvexPos (pts : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ x ∈ pts, x ∉ convexHull ℝ (↑(pts.erase x) : Set (EuclideanSpace ℝ (Fin 2)))

def ThresholdHolds (N n : ℕ) : Prop :=
  ∀ pts : Finset (EuclideanSpace ℝ (Fin 2)), pts.card = N → GenPos pts →
    ∃ sub ⊆ pts, sub.card = n ∧ ConvexPos sub

def claim_1 : Prop :=
  ∀ n : ℕ, n ≥ 3 → ∃ ESn : ℕ,
    ThresholdHolds ESn n ∧
    (∀ m : ℕ, ESn ≤ m → ThresholdHolds m n) ∧
    (∀ m : ℕ, m < ESn → ¬ ThresholdHolds m n)

end Audit.A3319s11
