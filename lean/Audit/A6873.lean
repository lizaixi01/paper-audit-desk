import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6873

noncomputable def intLogistic (μ : ℕ) (x : ℤ) : ℤ := (μ : ℤ) * x * (x + 1)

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

noncomputable def transientIndex {n : ℕ} (x : ZMod (3 ^ n)) : ℕ :=
  letI : NeZero (3 ^ n) := threeNeZero n
  if x.val % 3 = 0 then 0 else if x.val % 3 = 2 then 1 else 2

noncomputable def orbitInt (μ : ℕ) {n : ℕ} (x : ZMod (3 ^ n)) (i : ℕ) : ℤ :=
  letI : NeZero (3 ^ n) := threeNeZero n
  (((ringLogistic μ)^[i] x).val : ℤ)

noncomputable def valuationCondition (μ : ℕ) (x : ℤ) (i t : ℕ) : Prop :=
  letI : NeZero (3 ^ t) := threeNeZero t
  ((intLogistic μ)^[i] x : ZMod (3 ^ t)) = (x : ZMod (3 ^ t))

def valuationSet (μ : ℕ) (x : ℤ) (i : ℕ) : Set ℕ := {t : ℕ | valuationCondition μ x i t}

def claim_1 : Prop :=
  ∀ (n μ : ℕ) (x₀ : ZMod (3 ^ n)), 0 < n →
    (let i := transientIndex x₀
     let x : ℤ := orbitInt μ x₀ i
     ∀ v : ℕ, IsGreatest (valuationSet μ x (μ % 3)) v →
       ((n ≥ v → sequencePeriod μ x₀ = (μ % 3) * 3 ^ (n - v)) ∧
        (n < v → sequencePeriod μ x₀ ≤ μ % 3)))

noncomputable def maximumPeriod (n μ : ℕ) : ℕ :=
  letI : NeZero (3 ^ n) := threeNeZero n
  Finset.univ.sup (fun x : ZMod (3 ^ n) => sequencePeriod μ x)

def claim_2 : Prop :=
  ∀ (n μ : ℕ), 0 < n →
    (maximumPeriod n μ : ℚ) =
      if μ % 3 = 0 then 1
      else if μ % 3 = 1 then (3 : ℚ) ^ ((n : ℤ) - 2)
      else if μ % 9 = 2 ∨ μ % 9 = 5 then 2 * (3 : ℚ) ^ ((n : ℤ) - 2)
      else if μ % 9 = 8 ∧ μ % 27 ≠ 17 then 2 * (3 : ℚ) ^ ((n : ℤ) - 3)
      else 2 * (3 : ℚ) ^ ((n : ℤ) - 4)

end Audit.A6873
