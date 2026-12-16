import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2812s9

noncomputable def denumerant (k n : ℕ) (a : ℕ → ℕ) : ℕ :=
  Nat.card {x : Fin k → ℕ // ∑ j, x j * a (j.val + 1) = n}

def aperyPred (k p i : ℕ) (a : ℕ → ℕ) (m : ℕ) : Prop :=
  Nat.ModEq (a 1) m i ∧ p < denumerant k m a ∧
    ¬ ∃ t, m = t + a 1 ∧ p < denumerant k t a

noncomputable def aperyM (k p i : ℕ) (a : ℕ → ℕ) : ℕ :=
  @dite ℕ (∃! m, aperyPred k p i a m) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => 0)

noncomputable def powSum (k p μ : ℕ) (a : ℕ → ℕ) : ℚ :=
  @dite ℚ ({n : ℕ | denumerant k n a ≤ p}.Finite) (Classical.propDecidable _)
    (fun h => ∑ n ∈ h.toFinset, (n : ℚ) ^ μ) (fun _ => 0)

def claim_1 : Prop :=
  ∀ (k p : ℕ) (a : ℕ → ℕ),
    2 ≤ k →
    (∀ i, 1 ≤ i → i ≤ k → 0 < a i) →
    Finset.gcd (Finset.Icc 1 k) a = 1 →
    (∀ i, 1 ≤ i → i ≤ k → a 1 ≤ a i) →
    powSum k p 6 a =
      1 / (7 * (a 1 : ℚ)) * ∑ i ∈ Finset.Ico 1 (a 1), (aperyM k p i a : ℚ) ^ 7
      - 1 / 2 * ∑ i ∈ Finset.Ico 1 (a 1), (aperyM k p i a : ℚ) ^ 6
      + (a 1 : ℚ) / 2 * ∑ i ∈ Finset.Ico 1 (a 1), (aperyM k p i a : ℚ) ^ 5
      - (a 1 : ℚ) ^ 3 / 6 * ∑ i ∈ Finset.Ico 1 (a 1), (aperyM k p i a : ℚ) ^ 3
      + (a 1 : ℚ) ^ 5 / 42 * ∑ i ∈ Finset.Ico 1 (a 1), (aperyM k p i a : ℚ)

end Audit.A2812s9
