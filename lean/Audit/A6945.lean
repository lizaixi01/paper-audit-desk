import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6945

def energyCount (A : Finset ℤ) : ℕ :=
  (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun z => z.1.1 + z.1.2 = z.2.1 + z.2.2)).card

def differences (A : Finset ℤ) : Finset ℤ :=
  (A ×ˢ A).image (fun p => p.1 - p.2)

def claim_1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ A : Finset ℤ, c * (A.card : ℝ)^3 ≤ (energyCount A : ℝ) →
      ∃ B : Finset ℤ, B ⊆ A ∧ c₁ * (A.card : ℝ) ≤ (B.card : ℝ) ∧
        ((differences B).card : ℝ) ≤ c₂ * (A.card : ℝ)

def overlapCount (A : Finset ℤ) (k : ℤ) : ℕ :=
  (A ∩ A.image (fun a => a + k)).card

def goodSample (N K : ℕ) (A : Finset ℤ) : Prop :=
  (∀ k : ℤ, k ≠ 0 → (overlapCount A k : ℝ) ≤ 2 * N / (K : ℝ)) ∧
  (∀ k : ℤ, k ≠ 0 → (|k| : ℝ) < (K : ℝ) * N / 10 →
    (N : ℝ) / (2 * K) < (overlapCount A k : ℝ)) ∧
  (N : ℝ) / 2 ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ 2 * N

noncomputable def sampleProbability (N K : ℕ) : ℝ := by
  classical
  let block := Finset.Ioc ((K : ℤ) * N) (2 * (K : ℤ) * N)
  let p := 1 / (K : ℝ)
  exact ∑ A ∈ block.powerset.filter (goodSample N K),
    p ^ A.card * (1 - p) ^ (block.card - A.card)

def claim_2 : Prop :=
  ∃ cap : ℕ → ℕ, Filter.Tendsto cap Filter.atTop Filter.atTop ∧
    ∀ K : ℕ → ℕ, Filter.Tendsto K Filter.atTop Filter.atTop →
      (∀ᶠ N in Filter.atTop, K N ≤ cap N) →
      ∀ᶠ N in Filter.atTop, 0 < sampleProbability N (K N)

end Audit.A6945
