import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5435s8

open scoped Classical

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Flat (n : ℕ) := AffineSubspace ℝ (Space n)

def OfDim {n : ℕ} (W : Flat n) (d : ℕ) : Prop :=
  (W : Set (Space n)).Nonempty ∧ Module.finrank ℝ W.direction = d

noncomputable def through {n : ℕ} (L : Finset (Flat n)) (p : Space n) : ℕ :=
  (L.filter (fun l => p ∈ l)).card

def planesCapped (L : Finset (Flat 3)) (B : ℕ) : Prop :=
  ∀ W : Flat 3, OfDim W 2 → (L.filter (fun l => l ≤ W)).card ≤ B

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (L : Finset (Flat 3)) (B : ℕ) (S : Finset (Space 3)),
    3 ≤ k → (∀ l ∈ L, OfDim l 1) → planesCapped L B →
    (∀ p ∈ S, k ≤ through L p ∧ through L p ≤ 2*k) →
    (S.card : ℝ) ≤ C * ((L.card : ℝ) ^ ((3 : ℝ)/2) / (k : ℝ)^2 +
      (L.card : ℝ) * B / (k : ℝ)^3 + (L.card : ℝ) / k)

end Audit.A5435s8
