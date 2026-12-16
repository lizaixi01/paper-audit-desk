import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5435s2

open scoped Classical

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Flat (n : ℕ) := AffineSubspace ℝ (Space n)

def OfDim {n : ℕ} (W : Flat n) (d : ℕ) : Prop :=
  (W : Set (Space n)).Nonempty ∧ Module.finrank ℝ W.direction = d

noncomputable def through {n : ℕ} (L : Finset (Flat n)) (p : Space n) : ℕ :=
  (L.filter (fun l => p ∈ l)).card

def rich (L : Finset (Flat 2)) (k : ℕ) : Set (Space 2) := {p | k ≤ through L p}

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (L : Finset (Flat 2)) (k : ℕ), 2 ≤ k →
    (∀ l ∈ L, OfDim l 1) →
    (rich L k).Finite ∧ ((rich L k).ncard : ℝ) ≤
      C * ((L.card : ℝ)^2 / (k : ℝ)^3 + (L.card : ℝ) / k)

end Audit.A5435s2
