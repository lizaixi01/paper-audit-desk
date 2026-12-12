import Mathlib

set_option autoImplicit false

namespace Audit.A2540s2

def primeCountingPaper (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter Nat.Prime).card
noncomputable def relativeDensityCount (A : Set ℕ) (N : ℕ) : ℝ :=
  (primeCountingPaper N : ℝ)⁻¹ * (((A ∩ Set.Icc 1 N).ncard : ℕ) : ℝ)
def containsInfinitelyManyProgressions (A : Set ℕ) (k : ℕ) : Prop :=
  Set.Infinite {f : Fin k → ℕ | (∃ a : ℕ, ∃ d : ℕ, 0 < d ∧ ∀ i : Fin k, f i = a + (i : ℕ) * d) ∧ ∀ i : Fin k, f i ∈ A}
def claim_1 : Prop :=
  ∀ A : Set ℕ,
    A ⊆ {p : ℕ | Nat.Prime p} →
    0 < Filter.limsup (fun N : ℕ => relativeDensityCount A N) Filter.atTop →
    ∀ k : ℕ+, containsInfinitelyManyProgressions A (k : ℕ)

end Audit.A2540s2
