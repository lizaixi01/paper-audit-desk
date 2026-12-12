import Mathlib

set_option autoImplicit false

namespace Audit.A2393s2

open Classical

def isingF (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n - 1), x i * x (i + 1)

def gradIsing (n : ℕ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then x 1
  else if i = n - 1 then x (n - 2)
  else x (i - 1) + x (i + 1)

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (z : ℕ → ℕ),
      (∀ i : ℕ, i < n → z i = 0 ∨ z i = 1 ∨ z i = 2) →
      ∃ (x : ℕ → ℝ),
        (∀ i : ℕ, i < n → x i = 0 ∨ x i = 1) ∧
        (n : ℝ) / 3 ≤
          (((Finset.range n).filter (fun i => gradIsing n x i = (z i : ℝ))).card : ℝ)

end Audit.A2393s2
