import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7617

def threeNeZero (n : ℕ) : NeZero (3 ^ n) := ⟨by positivity⟩

noncomputable def ringLogistic (μ : ℕ) {n : ℕ} (x : ZMod (3 ^ n)) : ZMod (3 ^ n) :=
  (μ : ZMod (3 ^ n)) * x * (x + 1)

noncomputable def sequenceOrbit (μ : ℕ) {n : ℕ} (x : ZMod (3 ^ n)) : ℕ → ZMod (3 ^ n) :=
  fun k => (ringLogistic μ)^[k] x

def UltimatelyPeriodic (μ : ℕ) {n : ℕ} (x : ZMod (3 ^ n)) (L : ℕ) : Prop :=
  0 < L ∧ ∃ m : ℕ, ∀ k : ℕ, sequenceOrbit μ x (k + m + L) = sequenceOrbit μ x (k + m)

noncomputable def sequencePeriod (μ : ℕ) {n : ℕ} (x : ZMod (3 ^ n)) : ℕ := by
  classical
  exact if h : ∃ L : ℕ, UltimatelyPeriodic μ x L then Nat.find h else 0

noncomputable def maximumPeriod (n μ : ℕ) : ℕ :=
  letI : NeZero (3 ^ n) := threeNeZero n
  Finset.univ.sup (fun x : ZMod (3 ^ n) => sequencePeriod μ x)

def claim_2 : Prop :=
  ∀ (n : ℕ) (μ : ZMod (3 ^ n)), 4 ≤ n →
    (maximumPeriod n μ.val : ℚ) =
      if μ.val % 3 = 0 then 1
      else if μ.val % 3 = 1 then (3 : ℚ) ^ ((n : ℤ) - 2)
      else if μ.val % 9 = 2 ∨ μ.val % 9 = 5 then 2 * (3 : ℚ) ^ ((n : ℤ) - 2)
      else if μ.val % 9 = 8 ∧ μ.val % 27 ≠ 17 then 2 * (3 : ℚ) ^ ((n : ℤ) - 3)
      else 2 * (3 : ℚ) ^ ((n : ℤ) - 4)

end Audit.A7617
