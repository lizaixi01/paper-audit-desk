import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s2

def autocorrelation {N : ℕ} (s : Fin N → ℤ) (k : ℕ) : ℤ :=
  ∑ i : Fin (N - k), (s ⟨i.val, by omega⟩ * s ⟨i.val + k, by omega⟩)

def energy {N : ℕ} (s : Fin N → ℤ) : ℤ :=
  ∑ k ∈ Finset.Ico 1 N, autocorrelation s k ^ 2

def meritFactor {N : ℕ} (s : Fin N → ℤ) : ℚ :=
  (N : ℚ) ^ 2 / (2 * (energy s : ℚ))

def isBinarySequence {N : ℕ} (s : Fin N → ℤ) : Prop :=
  ∀ i, s i = 1 ∨ s i = -1

def isBarkerSequence {N : ℕ} (s : Fin N → ℤ) : Prop :=
  isBinarySequence s ∧ ∀ k : ℕ, k < N →
    |autocorrelation s k| = ((N - k : ℕ) % 2 : ℤ)

def claim_1 : Prop :=
  ∀ (N : ℕ) (s : Fin N → ℤ),
    isBarkerSequence s →
      meritFactor s = if Even N then (N : ℚ)
        else (N : ℚ) ^ 2 / ((N : ℚ) - 1)

end Audit.A3489s2
