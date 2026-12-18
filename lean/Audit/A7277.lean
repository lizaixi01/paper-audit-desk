import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7277

open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology

noncomputable def truncation (a : ℕ → ℤ) (N : ℕ) : Finset ℤ := by
  classical
  exact (Finset.range N).image fun i => a (i + 1)

noncomputable def additiveEnergy (A : Finset ℤ) : ℕ := by
  classical
  exact (((A.product A).product (A.product A)).filter
    fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2).card

noncomputable def nearestDist (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

noncomputable def pairCorrelation (a : ℕ → ℤ) (s : ℝ) (N : ℕ) (α : ℝ) : ℝ := by
  classical
  exact (((Finset.range N).offDiag.filter fun ij =>
    nearestDist (α * ((a (ij.1 + 1) : ℝ) - (a (ij.2 + 1) : ℝ))) ≤ s / (N : ℝ)).card : ℝ) /
      (N : ℝ)

def poissonian (a : ℕ → ℤ) (α : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    Tendsto (fun N => pairCorrelation a s N α) atTop (𝓝 (2 * s))

def almostAllUnit (P : ℝ → Prop) : Prop :=
  volume ((Set.Icc (0 : ℝ) 1) \ {α | P α}) = 0

def distinctPositive (a : ℕ → ℤ) : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a m = a n → m = n

noncomputable def logFactor (N : ℕ) : ℝ :=
  Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (Real.log (N : ℝ)))) /
    Real.sqrt (Real.log (Real.log (N : ℝ)))

noncomputable def differenceSet (B : Finset ℤ) : Finset ℤ := by
  classical
  exact (B.product B).image fun p => p.1 - p.2

noncomputable def randomSet (K N : ℕ) (ω : Fin (K * N) → Bool) : Finset ℤ := by
  classical
  exact (Finset.univ.filter fun i => ω i = true).image fun i => (K * N : ℤ) + ((i : ℕ) + 1)

noncomputable def bernoulliMeasure (K : ℕ) : Measure Bool :=
  (K : ℝ≥0∞)⁻¹ • Measure.dirac true + (1 - (K : ℝ≥0∞)⁻¹) • Measure.dirac false

def claim_1 : Prop :=
  ∀ a : ℕ → ℤ, distinctPositive a → ∀ ε : ℝ, 0 < ε →
    (∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (additiveEnergy (truncation a N) : ℝ) ≤ C * (N : ℝ) ^ (3 - ε)) →
    almostAllUnit (poissonian a) ∧
    ∀ d : ℝ, 0 < d →
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |a (n + 1)| ≤ C * ((n + 1 : ℕ) : ℝ) ^ d) →
      dimH {α : ℝ | ¬ poissonian a α} ≤ ENNReal.ofReal ((d + 3 - ε) / (d + 3))

def claim_2 : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ m : Fin M → ℕ, (∀ i, 0 < m i) → Function.Injective m →
    ∀ b : Fin M → ℝ, (∑ i, (b i) ^ 2) ≤ 1 →
      (∑ i : Fin M, ∑ j : Fin M,
        b i * b j * (Nat.gcd (m i) (m j) : ℝ) /
          Real.sqrt ((m i : ℝ) * (m j : ℝ))) ≤
        Real.exp (κ * logFactor M)

def claim_3 : Prop :=
  ∃ kappaHat : ℝ, 0 < kappaHat ∧ ∃ N₀ : ℕ, ∀ s : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, N₀ ≤ N →
      ∀ (a : ℕ → ℤ), distinctPositive a → 2 * s ≤ (N : ℝ) →
        ∫ α in (0 : ℝ)..1,
          (pairCorrelation a s N α - 2 * ((N : ℝ) - 1) * s / (N : ℝ)) ^ 2 ≤
          C * (additiveEnergy (truncation a N) : ℝ) * (N : ℝ) ^ (-3 : ℤ) *
            Real.exp (kappaHat * logFactor N)

def claim_4 : Prop :=
  ∀ c : ℝ, 0 < c →
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ A : Finset ℤ,
        c * (A.card : ℝ) ^ 3 ≤ (additiveEnergy A : ℝ) →
        ∃ B : Finset ℤ, B ⊆ A ∧
          c₁ * (A.card : ℝ) ≤ (B.card : ℝ) ∧
          ((differenceSet B).card : ℝ) ≤ c₂ * (A.card : ℝ)

def claim_5 : Prop :=
  ∀ K : ℕ → ℕ, (∀ N, 0 < K N) →
    ∀ N : ℕ, 0 < Measure.pi (fun _ : Fin (K N * N) => bernoulliMeasure (K N))
      {ω | (∀ k : ℤ, k ≠ 0 →
            (((randomSet (K N) N ω) ∩ ((randomSet (K N) N ω).image fun x => x + k)).card : ℝ) ≤
              2 * (N : ℝ) / (K N : ℝ)) ∧
          (∀ k : ℤ, k ≠ 0 → |(k : ℝ)| < (K N : ℝ) * (N : ℝ) / 10 →
            (N : ℝ) / (2 * (K N : ℝ)) <
              (((randomSet (K N) N ω) ∩ ((randomSet (K N) N ω).image fun x => x + k)).card : ℝ)) ∧
          ((N : ℝ) / 2 ≤ ((randomSet (K N) N ω).card : ℝ) ∧
            ((randomSet (K N) N ω).card : ℝ) ≤ 2 * (N : ℝ))}

end Audit.A7277
