import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s6

def spinSequence (N : ℕ) := ℕ → ℤ

def IsSpinSequence (N : ℕ) (s : spinSequence N) : Prop :=
  ∀ i, i < N → s i = 1 ∨ s i = -1

def correlation (N : ℕ) (s : spinSequence N) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (N - k), s i * s (i + k)

def fixedSpin (N m i : ℕ) : Prop :=
  i < m ∨ i + m ≥ N

def completion (N m : ℕ) (s t : spinSequence N) : Prop :=
  ∀ i, i < N → fixedSpin N m i → t i = s i

def freeCorrelations (N m k : ℕ) (s : spinSequence N) : Set ℤ :=
  {x | ∃ t : spinSequence N, IsSpinSequence N t ∧ completion N m s t ∧
    x = |correlation N t k|}

noncomputable def minFreeCorrelation (N m k : ℕ) (s : spinSequence N) : ℤ :=
  sInf (freeCorrelations N m k s)

def b (N k : ℕ) : ℕ :=
  (N - k) % 2

def fHat (N m k : ℕ) : ℤ :=
  if k ≥ N - m then 0
  else if (N : ℚ) / 2 ≤ (k : ℚ) ∧ k < N - m then
    2 * ((N - m - k : ℕ) : ℤ)
  else ((N - 2 * m : ℕ) : ℤ)

def claim_1 : Prop :=
  ∀ (N m k : ℕ) (s : spinSequence N),
    2 * m ≤ N → k < N → IsSpinSequence N s →
    minFreeCorrelation N m k s ≥
      max ((b N k : ℕ) : ℤ) (|correlation N s k| - 2 * fHat N m k)

end Audit.A3489s6
