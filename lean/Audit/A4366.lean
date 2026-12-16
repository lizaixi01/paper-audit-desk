import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4366

noncomputable def intLogistic (μ : ℕ) (x : ℤ) : ℤ := (μ : ℤ) * x * (x + 1)

def threeNeZero (n : ℕ) : NeZero (3 ^ n) := ⟨by positivity⟩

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
  x.val % 3

noncomputable def valuationCondition (μ : ℕ) (x : ℤ) (i t : ℕ) : Prop :=
  letI : NeZero (3 ^ t) := threeNeZero t
  ((intLogistic (μ % 3))^[i] x : ZMod (3 ^ t)) = (x : ZMod (3 ^ t))

def claim_1 : Prop :=
  ∀ (μ : ℕ) (x : ℤ) (i w t : ℕ), 2 ≤ w → 1 ≤ t →
    μ % 3 = 1 ∨ μ % 3 = 2 → x % 3 = 0 →
    valuationCondition μ x i w → ¬ valuationCondition μ x i (w + 1) →
    valuationCondition μ x (i * 3 ^ t) (w + t) ∧
      ¬ valuationCondition μ x (i * 3 ^ t) (w + t + 1)

def claim_2 : Prop :=
  ∀ (n μ : ℕ) (x₀ : ZMod (3 ^ n)),
    let i := transientIndex x₀
    let x : ℤ := (x₀.val : ℤ)
    ∃ v : ℕ, (∀ t : ℕ, valuationCondition μ x i t ↔ t ≤ v) ∧
      ((n ≥ v → sequencePeriod μ x₀ = (μ % 3) * 3 ^ (n - v)) ∧
       (n < v → sequencePeriod μ x₀ ≤ μ % 3))

noncomputable def maximumPeriod (n μ : ℕ) : ℕ :=
  letI : NeZero (3 ^ n) := threeNeZero n
  Finset.univ.sup (fun x : ZMod (3 ^ n) => sequencePeriod μ x)

def claim_3 : Prop :=
  ∀ (n μ : ℕ),
    maximumPeriod n μ =
      if μ % 3 = 0 then 1
      else if μ % 3 = 1 then 3 ^ (n - 2)
      else if μ % 9 = 2 ∨ μ % 9 = 5 then 2 * 3 ^ (n - 2)
      else if μ % 9 = 8 ∧ μ % 27 ≠ 17 then 2 * 3 ^ (n - 3)
      else 2 * 3 ^ (n - 4)

end Audit.A4366
