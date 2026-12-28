import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s18

open scoped BigOperators
open scoped Classical

noncomputable def onesCount (n : ℕ) (s : (Fin n × Fin n) → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => s ij = true)).card

noncomputable def vectorEuclidNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (x i) ^ 2)

noncomputable def matrixVectorProduct {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, A i j * x j

noncomputable def spectralNorm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if n = 0 then 0 else
    sInf { c : ℝ | 0 ≤ c ∧
      ∀ x : Fin n → ℝ,
        vectorEuclidNorm (matrixVectorProduct A x) ≤ c * vectorEuclidNorm x }

noncomputable def entryMaxNorm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if n = 0 then 0 else
    sSup { r : ℝ | ∃ i j : Fin n, r = |A i j| }

noncomputable def maskedDifference {n : ℕ}
    (s : (Fin n × Fin n) → Bool) (p : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if s (i, j) = true then X i j else 0) - p * X i j

noncomputable def bernoulliProbability (n : ℕ) (p : ℝ)
    (E : ((Fin n × Fin n) → Bool) → Prop) : ℝ :=
  ∑ s : ((Fin n × Fin n) → Bool),
    if E s then
      p ^ onesCount n s * (1 - p) ^ (n * n - onesCount n s)
    else 0

noncomputable def spectralBoundEvent (n : ℕ) (p : ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (β C0 : ℝ)
    (s : (Fin n × Fin n) → Bool) : Prop :=
  p⁻¹ * spectralNorm (maskedDifference s p X) ≤
    C0 * Real.sqrt (β * (n : ℝ) * Real.log (n : ℝ) / p) * entryMaxNorm X

def claim_1 : Prop :=
  ∃ C0 : ℝ, 0 < C0 ∧
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (X : Matrix (Fin n) (Fin n) ℝ),
    ∀ (β : ℝ), 2 < β →
    ∀ (m : ℕ), 0 < m → m ≤ n * n →
      let p : ℝ := (m : ℝ) / ((n : ℝ) ^ 2)
      ((n : ℝ) * p ≥ β * Real.log (n : ℝ) →
        1 - Real.rpow (n : ℝ) (-β) ≤
          bernoulliProbability n p (spectralBoundEvent n p X β C0))

end Audit.A10219s18
