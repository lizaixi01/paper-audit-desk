import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2362

noncomputable def normalizedEntry (n : ℕ) (row col : Fin n × Fin n) : ℝ :=
  let kronecker : ℝ := if row.2 = col.2 then 1 else 0
  (if row.1 = col.1 then (n : ℝ) * kronecker + ((n : ℝ) - 1)
    else (n : ℝ) * kronecker - 1) / (n : ℝ)^2

def printedEntries (n : ℕ) : Set ℝ :=
  {2 * (n : ℝ) - 1, (n : ℝ) - 1, -1}

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n →
    Set.range (fun rc : (Fin n × Fin n) × (Fin n × Fin n) =>
      normalizedEntry n rc.1 rc.2) = printedEntries n

theorem refute_claim_1 : ¬ claim_1 := by
  intro printed
  have rangeAtThree := printed 3 (by decide)
  have occupies : normalizedEntry 3 (0,0) (0,0) ∈
      Set.range (fun rc : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) =>
        normalizedEntry 3 rc.1 rc.2) :=
    ⟨((0,0),(0,0)), rfl⟩
  rw [rangeAtThree] at occupies
  norm_num [printedEntries, normalizedEntry] at occupies

end Audit.A2362
