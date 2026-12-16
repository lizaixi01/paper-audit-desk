import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5082s7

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

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : Links n), (∀ e ∈ G, e.1 < e.2) → firstBetti G = 0 →
    ∀ X, cocycle G X → exactFlow G X

end Audit.A5082s7
