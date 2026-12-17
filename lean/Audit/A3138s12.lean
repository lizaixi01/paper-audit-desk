import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3138s12

def primesSet : Set ℤ :=
  {p : ℤ | ∃ q : ℕ, Nat.Prime q ∧ p = (q : ℤ)}

def discreteInterval (N : ℕ) : Set ℤ :=
  Set.Icc (1 : ℤ) (N : ℤ)

def claim_1 : Prop :=
  ∀ (A : Set ℤ),
    A ⊆ primesSet →
    (0 : ℝ) < (Filter.atTop : Filter ℕ).limsup
      (fun N => ((A ∩ discreteInterval N).ncard : ℝ) / ((primesSet ∩ discreteInterval N).ncard : ℝ)) →
    ∀ (k : ℕ), 1 ≤ k →
    ∀ (P : Fin k → Polynomial ℤ),
      (∀ i, (P i).eval 0 = 0) →
      Set.Infinite
        {t : Fin k → ℤ |
          ∃ (x m : ℤ), 0 < m ∧ (∀ i, x + (P i).eval m ∈ A) ∧ t = fun i => x + (P i).eval m}

end Audit.A3138s12
