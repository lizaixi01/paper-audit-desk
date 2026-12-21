import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9074

noncomputable def intLogistic (μ : ℕ) (x : ℤ) : ℤ := (μ : ℤ) * x * (x + 1)

theorem threeNeZero (n : ℕ) : NeZero (3 ^ n) := ⟨by positivity⟩

noncomputable def ringLogistic (μ : ℕ) {n : ℕ} (x : ZMod (3 ^ n)) : ZMod (3 ^ n) :=
  (μ : ZMod (3 ^ n)) * x * (x + 1)

noncomputable def sequenceOrbit (μ : ℕ) {n : ℕ} (x : ZMod (3 ^ n)) : ℕ → ZMod (3 ^ n) :=
  fun k => (ringLogistic μ)^[k] x

def UltimatelyPeriodic (μ : ℕ) {n : ℕ} (x : ZMod (3 ^ n)) (L : ℕ) : Prop :=
  0 < L ∧ ∃ m : ℕ, ∀ k : ℕ,
    sequenceOrbit μ x (k + m + L) = sequenceOrbit μ x (k + m)

noncomputable def sequencePeriod (μ : ℕ) {n : ℕ} (x : ZMod (3 ^ n)) : ℕ := by
  classical
  exact if h : ∃ L : ℕ, UltimatelyPeriodic μ x L then Nat.find h else 0

noncomputable def transientIndex {n : ℕ} (x : ZMod (3 ^ n)) : ℕ :=
  letI : NeZero (3 ^ n) := threeNeZero n
  if x.val % 3 = 0 then 0
  else if x.val % 3 = 2 then 1
  else 2

noncomputable def orbitInt (μ : ℕ) {n : ℕ} (x : ZMod (3 ^ n)) (i : ℕ) : ℤ := by
  letI : NeZero (3 ^ n) := threeNeZero n
  exact (((ringLogistic μ)^[i] x).val : ℤ)

noncomputable def valuationCondition (μ : ℕ) (x : ℤ) (i t : ℕ) : Prop :=
  letI : NeZero (3 ^ t) := threeNeZero t
  ((intLogistic μ)^[i] x : ZMod (3 ^ t)) = (x : ZMod (3 ^ t))

noncomputable def valuationMax (μ : ℕ) (x : ℤ) : ℕ∞ :=
  sSup {v : ℕ∞ | ∃ t : ℕ, v = (t : ℕ∞) ∧ valuationCondition μ x (μ % 3) t}

def claim_1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (μ : ℕ) (x₀ : ZMod (3 ^ n)),
    let i := transientIndex x₀
    let x : ℤ := orbitInt μ x₀ i
    let v : ℕ∞ := valuationMax μ x
    (∀ k : ℕ, v = (k : ℕ∞) → k ≤ n →
      sequencePeriod μ x₀ = (μ % 3) * 3 ^ (n - k)) ∧
    ((n : ℕ∞) < v →
      sequencePeriod μ x₀ ≤ μ % 3)

noncomputable def maximumPeriod (n μ : ℕ) : ℕ := by
  letI : NeZero (3 ^ n) := threeNeZero n
  exact Finset.univ.sup (fun x : ZMod (3 ^ n) => sequencePeriod μ x)

def claim_2 : Prop :=
  ∀ (n μ : ℕ), 1 ≤ n →
    (maximumPeriod n μ : ℚ) =
      if μ % 3 = 0 then (1 : ℚ)
      else if μ % 3 = 1 then (3 : ℚ) ^ ((n : ℤ) - 2)
      else if μ % 9 = 2 ∨ μ % 9 = 5 then 2 * (3 : ℚ) ^ ((n : ℤ) - 2)
      else if μ % 9 = 8 ∧ μ % 27 ≠ 17 then 2 * (3 : ℚ) ^ ((n : ℤ) - 3)
      else 2 * (3 : ℚ) ^ ((n : ℤ) - 4)

end Audit.A9074
