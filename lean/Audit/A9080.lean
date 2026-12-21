import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9080

open scoped BigOperators Topology MeasureTheory ENNReal NNReal
open MeasureTheory Filter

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

def overlapCount (A : Finset ℤ) (k : ℤ) : ℕ :=
  (A ∩ A.image (fun a => a + k)).card

def goodSample (N K : ℕ) (A : Finset ℤ) : Prop :=
  (∀ k : ℤ, k ≠ 0 → (overlapCount A k : ℝ) ≤ 2 * (N : ℝ) / (K : ℝ)) ∧
  (∀ k : ℤ, k ≠ 0 → (|k| : ℝ) < (K : ℝ) * (N : ℝ) / 10 →
    (N : ℝ) / (2 * (K : ℝ)) < (overlapCount A k : ℝ)) ∧
  (N : ℝ) / 2 ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ 2 * (N : ℝ)

noncomputable def sampleProbability (N K : ℕ) : ℝ := by
  classical
  let block := Finset.Ioc ((K : ℤ) * (N : ℤ)) (2 * (K : ℤ) * (N : ℤ))
  let p := 1 / (K : ℝ)
  exact ∑ A ∈ block.powerset.filter (goodSample N K),
    p ^ A.card * (1 - p) ^ (block.card - A.card)

/-- Theorem 1: Additive energy power saving implies metric Poissonian pair correlation and Hausdorff bound. -/
def claim_1 : Prop :=
  ∀ a : ℕ → ℤ, distinctPositive a →
    ∀ ε : ℝ, 0 < ε →
      (∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (additiveEnergy (truncation a N) : ℝ) ≤ C * (N : ℝ) ^ (3 - ε)) →
      almostAllUnit (poissonian a) ∧
      ∀ d : ℝ, 0 < d →
        (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
          |(a (n + 1) : ℝ)| ≤ C * ((n + 1 : ℕ) : ℝ) ^ d) →
        (dimH {α : ℝ | ¬ poissonian a α}).toReal ≤
          (d + 3 - ε) / (d + 3)

/-- Lemma 1: Bondarenko-Seip upper bound for GCD sums. -/
def claim_2 : Prop :=
  ∃ κ : ℝ, 0 < κ ∧
    ∀ M : ℕ,
      0 < Real.log (M : ℝ) →
      0 < Real.log (Real.log (M : ℝ)) →
      0 < Real.log (Real.log (Real.log (M : ℝ))) →
      ∀ m : Fin M → ℕ, (∀ i, 0 < m i) → Function.Injective m →
      ∀ b : Fin M → ℝ, (∑ i, (b i) ^ 2) ≤ 1 →
        (∑ i : Fin M, ∑ j : Fin M,
          b i * b j * (Nat.gcd (m i) (m j) : ℝ) /
            Real.sqrt ((m i : ℝ) * (m j : ℝ))) ≤
          Real.exp (κ * logFactor M)

/-- Lemma 3: L2 variance estimate for pair correlations. -/
def claim_3 : Prop :=
  ∃ kappaHat : ℝ, 0 < kappaHat ∧
    ∀ s : ℝ, 0 ≤ s → ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℕ → ℤ), distinctPositive a →
      ∀ (N : ℕ),
        0 < Real.log (N : ℝ) →
        0 < Real.log (Real.log (N : ℝ)) →
        0 < Real.log (Real.log (Real.log (N : ℝ))) →
        2 * s ≤ (N : ℝ) →
        (∫ α in (0 : ℝ)..1,
          (pairCorrelation a s N α - 2 * ((N : ℝ) - 1) * s / (N : ℝ)) ^ 2) ≤
          C * (additiveEnergy (truncation a N) : ℝ) * ((N : ℝ) ^ (-3 : ℤ)) *
            Real.exp (kappaHat * logFactor N)

/-- Lemma 6: Positive probability of the three autocorrelation and size properties for random subsets. -/
def claim_4 : Prop :=
  ∃ K : ℕ → ℕ, (∀ N, 1 ≤ K N) ∧ Tendsto K atTop atTop ∧
    ∀ N : ℕ, 1 ≤ N → 0 < sampleProbability N (K N)

end Audit.A9080
