import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4338s3

open Set
open scoped Classical

abbrev Clocks (n : ℕ) := Fin n → ℕ → ℝ

def valid {n : ℕ} (c : Clocks n) (lo hi : ℝ) :=
  0 < lo ∧ (∀ i, c i 0 = 0) ∧
  ∀ i k, lo ≤ c i (k+1) - c i k ∧ c i (k+1) - c i k ≤ hi

abbrev Weights (n : ℕ) := ℝ → Fin n → Fin n → ℝ
abbrev Reception (n : ℕ) := ℝ → Fin n → Set (Fin n)
abbrev Digraph (n : ℕ) := Fin n → Fin n → Prop

def allowed {n : ℕ} (w : Weights n) (r : Reception n) (c : Clocks n) :=
  (∀ t i j, 0 ≤ w t i j) ∧
  ∀ i k j, j ∈ r (c i k) i → j ≠ i ∧ 0 < w (c i k) i j

def inNeighbors {n : ℕ} (G : Digraph n) (i : Fin n) :=
  {j | j ≠ i ∧ G j i}

def edges {n : ℕ} (A : Fin n → Fin n → ℝ) : Digraph n :=
  fun j i => 0 < A i j

def effective {n : ℕ} (c : Clocks n) (r : Reception n) (t : ℝ) : Digraph n :=
  fun j i => j ≠ i ∧ ∃ k, t ∈ Ico (c i k) (c i (k+1)) ∧ j ∈ r (c i k) i

noncomputable def scaled {n : ℕ} (w : Weights n) (r : Reception n) (c : Clocks n)
    (k : Fin n → ℕ) (i j : Fin n) : ℝ :=
  let u := c i (k i)
  if r u i = ∅ then (if j = i then 1 else 0)
  else if j = i then 0
  else w u i j / ∑ a ∈ (r u i).toFinset, w u i a

def claim_1 : Prop := ∀ (n : ℕ) (c : Clocks n) (lo hi : ℝ), valid c lo hi →
  ∀ (w : Weights n) (r : Reception n), allowed w r c →
  ∀ t : ℝ, 0 ≤ t → ∀ k : Fin n → ℕ, (∀ i, t ∈ Ico (c i (k i)) (c i (k i+1))) →
  let G := edges (scaled w r c k)
  (∀ i, inNeighbors G i = inNeighbors (effective c r t) i) ∧
  (∀ j i, (G j i ∧ j ≠ i) ↔ effective c r t j i)

end Audit.A4338s3
