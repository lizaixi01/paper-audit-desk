import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5082s8

abbrev Links (n : ℕ) := Finset (Fin n × Fin n)

def linked {n : ℕ} (G : Links n) (i j : Fin n) : Prop :=
  (i,j) ∈ G ∨ (j,i) ∈ G

def cocycle {n : ℕ} (G : Links n) (X : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, X i j = -X j i) ∧ (∀ i j, ¬linked G i j → X i j = 0) ∧
  ∀ i j k, linked G i j → linked G j k → linked G k i →
    X i j + X j k + X k i = 0

def exactFlow {n : ℕ} (G : Links n) (X : Fin n → Fin n → ℝ) : Prop :=
  ∃ s : Fin n → ℝ, ∀ i j, X i j = if (i,j) ∈ G ∨ (j,i) ∈ G then s j - s i else 0

noncomputable def firstBetti {n : ℕ} (G : Links n) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ {X | cocycle G X}) -
  Module.finrank ℝ (Submodule.span ℝ {X | exactFlow G X})

noncomputable def zeroBettiProb (n : ℕ) (p : ℝ) : ℝ :=
  let edges : Links n := Finset.univ.filter (fun e => e.1 < e.2)
  ∑ G ∈ edges.powerset, if firstBetti G = 0 then
    p ^ G.card * (1-p) ^ (edges.card - G.card) else 0

open Filter Topology

/-- Theorem 5.3. Except when both asymptotic inequalities of (28) hold. -/
def claim_1 : Prop :=
  ∀ p : ℕ → ℝ, (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) →
    ¬ (Tendsto (fun n : ℕ => (n : ℝ)^2 * p n) atTop atTop ∧
      Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 0)) →
    Tendsto (fun n => zeroBettiProb n (p n)) atTop (𝓝 1)

end Audit.A5082s8
