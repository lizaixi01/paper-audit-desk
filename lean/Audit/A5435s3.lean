import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5435s3

open scoped Classical

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Flat (n : ℕ) := AffineSubspace ℝ (Space n)

def OfDim {n : ℕ} (W : Flat n) (d : ℕ) : Prop :=
  (W : Set (Space n)).Nonempty ∧ Module.finrank ℝ W.direction = d

noncomputable def through {n : ℕ} (L : Finset (Flat n)) (p : Space n) : ℕ :=
  (L.filter (fun l => p ∈ l)).card

def planesCapped (L : Finset (Flat 3)) (B : ℕ) : Prop :=
  ∀ W : Flat 3, OfDim W 2 → (L.filter (fun l => l ≤ W)).card ≤ B

def rich (L : Finset (Flat 3)) (k : ℕ) : Set (Space 3) := {p | k ≤ through L p}

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N k : ℕ) (L : Finset (Flat 3)),
    L.card = N^2 → (∀ l ∈ L, OfDim l 1) → planesCapped L N → 3 ≤ k → k ≤ N →
    (rich L k).Finite ∧ ((rich L k).ncard : ℝ) < C * ((N : ℝ)^3 / (k : ℝ)^2)

end Audit.A5435s3
