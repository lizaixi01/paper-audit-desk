import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2546s3

def DistLtOne {d : ℕ} (T : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ r

def DiameterEqOne {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ (1 : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ x ∈ S, ∃ y ∈ S, (1 : ℝ) - ε < dist x y)

def HasDiamOnePartition (d n : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin d)), DiameterEqOne S →
    ∃ c : EuclideanSpace ℝ (Fin d) → Fin n,
      ∀ i : Fin n,
        DistLtOne {x : EuclideanSpace ℝ (Fin d) | x ∈ S ∧ c x = i}

noncomputable def f (d : ℕ) : ℕ :=
  sInf {n : ℕ | HasDiamOnePartition d n}

def claim_1 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
    (f d : ℝ) ≥ (1.2 : ℝ) ^ Real.sqrt (d : ℝ)

end Audit.A2546s3
