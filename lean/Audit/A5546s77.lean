import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5546s77

def AccMinus (A : Set ℝ) : Set ℝ :=
  {x ∈ Set.Icc (0 : ℝ) 1 | ∃ u : ℕ → ℝ, StrictMono u ∧ (∀ n, u n ∈ A) ∧ Filter.Tendsto u Filter.atTop (nhds x)}

def AccPlus (A : Set ℝ) : Set ℝ :=
  {x ∈ Set.Icc (0 : ℝ) 1 | ∃ u : ℕ → ℝ, StrictAnti u ∧ (∀ n, u n ∈ A) ∧ Filter.Tendsto u Filter.atTop (nhds x)}

def AccBoth (A : Set ℝ) : Set ℝ := AccMinus A ∪ AccPlus A

def claim_1 : Prop :=
  ∀ (Cprime : Set ℝ) (f0 : ℝ),
    Cprime ⊆ Set.Icc (0 : ℝ) 1 →
    Cprime.Nonempty →
    Cprime.Countable →
    f0 ∈ Cprime →
    (∀ x ∈ Cprime, f0 ≤ x) →
    AccBoth Cprime = ∅ →
    Cprime.Finite ∧
    ∃ (n : ℕ) (c : ℕ → ℝ),
      c 0 = f0 ∧
      (∀ i < n, c i < c (i + 1)) ∧
      Cprime = c '' Set.Icc 0 n

end Audit.A5546s77
