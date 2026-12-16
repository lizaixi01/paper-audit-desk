import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5435s1

open scoped Classical

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Flat (n : ℕ) := AffineSubspace ℝ (Space n)

def OfDim {n : ℕ} (W : Flat n) (d : ℕ) : Prop :=
  (W : Set (Space n)).Nonempty ∧ Module.finrank ℝ W.direction = d

noncomputable def through {n : ℕ} (L : Finset (Flat n)) (p : Space n) : ℕ :=
  (L.filter (fun l => p ∈ l)).card

def joints {n : ℕ} (L : Finset (Flat n)) : Set (Space n) :=
  {p | ∃ (ls : Fin n ↪ Flat n) (v : Fin n → Space n),
    (∀ i, ls i ∈ L ∧ p ∈ ls i ∧ v i ∈ (ls i).direction) ∧ LinearIndependent ℝ v}

def claim_1 : Prop := ∀ n : ℕ, 3 ≤ n →
  ∃ C : ℝ, 0 < C ∧ ∀ L : Finset (Flat n), (∀ l ∈ L, OfDim l 1) →
    (joints L).Finite ∧ ((joints L).ncard : ℝ) ≤
      C * (L.card : ℝ) ^ (((n : ℝ) + 1) / n)

end Audit.A5435s1
