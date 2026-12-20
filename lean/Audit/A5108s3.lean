import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5108s3

abbrev Positions (m : ℕ) := Fin m × Fin m
abbrev Assignment (m : ℕ) := Positions m → Bool

def rowPair {m : ℕ} (H : Assignment m) (r : Fin m) : Prop :=
  ∃ j : ℕ, 2*j+1 < m ∧ ∀ c : Fin m, (H (r,c) = true ↔ c.val = 2*j ∨ c.val = 2*j+1)

noncomputable def printedFunction {m : ℕ} (H : Assignment m) : Bool := by
  classical
  exact if ∀ r : Fin m, rowPair H r then true else false

def toggleBlock {m : ℕ} (H : Assignment m) (B : Finset (Positions m)) : Assignment m :=
  fun x => if x ∈ B then !H x else H x

noncomputable def maxSensitivity (m : ℕ) : ℕ :=
  Finset.univ.sup (fun H : Assignment m =>
    (Finset.univ.filter (fun x : Positions m => printedFunction (toggleBlock H {x}) ≠ printedFunction H)).card)

noncomputable def maxBlockSensitivity (m : ℕ) : ℕ := by
  classical
  exact Finset.univ.sup (fun H : Assignment m =>
    (Finset.univ : Finset (Finset (Finset (Positions m)))).sup (fun D =>
      if (∀ B ∈ D, printedFunction (toggleBlock H B) ≠ printedFunction H) ∧
        (∀ B ∈ D, ∀ C ∈ D, B ≠ C → Disjoint B C) then D.card else 0))

def claim_1 : Prop :=
  ∀ m : ℕ, Even m → 2 * maxBlockSensitivity m = (maxSensitivity m)^2 ∧ (maxSensitivity m)^2 = m^2

end Audit.A5108s3
