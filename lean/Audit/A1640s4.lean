import Mathlib

set_option autoImplicit false

namespace Audit.A1640s4

def schubertPolytope (n k : ℕ) (s : Fin k → Fin n) : Set (Fin n → ℝ) :=
  convexHull ℝ {x | ∃ t : Fin k → Fin n,
    StrictMono t ∧
    (∀ j, t j ≤ s j) ∧
    x = fun i => if i ∈ Set.range t then 1 else 0}

def prefixSum (n : ℕ) (x : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val + 1 ≤ m then x i else 0

def claim_1 : Prop :=
  ∀ (n k : ℕ) (s : Fin k → Fin n), StrictMono s →
    schubertPolytope n k s =
      {x : Fin n → ℝ |
        (∀ i, 0 ≤ x i) ∧
        (∑ i : Fin n, x i) = (k : ℝ) ∧
        ∀ j : Fin k, ((j.val : ℝ) + 1) ≤ prefixSum n x (s j).val}

end Audit.A1640s4
