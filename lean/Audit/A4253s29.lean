import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4253s29

open scoped Classical

/-- A subset `B` of `Fin n` contains a non-trivial `k`-term arithmetic progression. -/
def HasKTermAP {n : ℕ} (k : ℕ) (B : Finset (Fin n)) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ j : ℕ, j < k → ∃ x : Fin n, x.val = a + j * d ∧ x ∈ B

/-- `A` is (δ, k)-Szemerédi if every subset `B ⊆ A` with `|B| ≥ δ |A|` contains a `k`-term AP. -/
def IsDeltaKSzemeredi {n : ℕ} (δ : ℝ) (k : ℕ) (A : Finset (Fin n)) : Prop :=
  ∀ B : Finset (Fin n), B ⊆ A → δ * (A.card : ℝ) ≤ (B.card : ℝ) → HasKTermAP k B

/-- Probability that the `p`-random subset `[n]_p` satisfies property `P`. -/
noncomputable def probSubset (n : ℕ) (p : ℝ) (P : Finset (Fin n) → Prop) : ℝ :=
  ∑ A : Finset (Fin n), if P A then p ^ A.card * (1 - p) ^ (n - A.card) else 0

/-- Section 4 observation 2 of arXiv:1204.6530v2:
For k ≥ 2 and δ in (0, 1), there exists c > 0 such that if p_n ≤ c * n^(-1/(k-1))
eventually, then Pr([n]_{p_n} is (δ, k)-Szemerédi) tends to 0 as n -> ∞. -/
def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c : ℝ, 0 < c ∧
        ∀ p : ℕ → ℝ, (∀ n : ℕ, 0 ≤ p n ∧ p n ≤ 1) →
          (∀ᶠ n : ℕ in Filter.atTop, p n ≤ c * (n : ℝ) ^ (-(1 / ((k : ℝ) - 1)))) →
          Filter.Tendsto (fun n : ℕ => probSubset n (p n) (IsDeltaKSzemeredi δ k))
            Filter.atTop (nhds 0)

end Audit.A4253s29
