import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s75

def upperDensityPos (A : Set ℕ) : Prop :=
  Filter.limsup (fun N : ℕ => ((Set.Icc 1 N ∩ A).ncard : ℝ) / (N : ℝ)) Filter.atTop > 0

def sumset (B C : Set ℕ) : Set ℕ :=
  {x : ℕ | ∃ b ∈ B, ∃ c ∈ C, b + c = x}

def directSum (B : Set ℕ) : Set ℕ :=
  {x : ℕ | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ b₁ + b₂ = x}

def questionYesAffirmative : Prop :=
  ∀ A : Set ℕ, upperDensityPos A →
    ∃ t : ℕ, ∃ B : Set ℕ, B.Infinite ∧ ∀ x ∈ directSum B, t + x ∈ A

def erdosSumsetConjecture : Prop :=
  ∀ A : Set ℕ, upperDensityPos A →
    ∃ B : Set ℕ, ∃ C : Set ℕ, B.Infinite ∧ C.Infinite ∧ ∀ x ∈ sumset B C, x ∈ A

def claim_1 : Prop :=
  questionYesAffirmative → erdosSumsetConjecture

end Audit.A3307s75
