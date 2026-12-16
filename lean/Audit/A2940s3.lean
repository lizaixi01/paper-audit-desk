import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2940s3

noncomputable def sensitivityAt (f : Finset ℕ → Bool) (n : ℕ) (H : Finset ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun i => f H ≠ f (symmDiff H {i}))).card

noncomputable def sensitivity (f : Finset ℕ → Bool) (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).powerset.sup (fun H => sensitivityAt f n H)

noncomputable def blockSensitivityAt (f : Finset ℕ → Bool) (n : ℕ) (H : Finset ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.powerset.filter (fun BSet =>
    (∀ B ∈ BSet, f H ≠ f (symmDiff H B)) ∧
    (∀ B₁ ∈ BSet, ∀ B₂ ∈ BSet, B₁ ≠ B₂ → Disjoint B₁ B₂))).sup Finset.card

noncomputable def blockSensitivity (f : Finset ℕ → Bool) (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).powerset.sup (fun H => blockSensitivityAt f n H)

def rubinsteinDelta (n i : ℕ) : Finset ℕ :=
  Finset.Icc ((i - 1) * Nat.sqrt n + 1) (i * Nat.sqrt n)

noncomputable def rubinsteinG (n i : ℕ) (H : Finset ℕ) : Bool :=
  letI := Classical.propDecidable
  decide (∃ j : ℕ, 2 * j ∈ rubinsteinDelta n i ∧ H ∩ rubinsteinDelta n i = {2 * j - 1, 2 * j})

noncomputable def rubinsteinF (n : ℕ) (H : Finset ℕ) : Bool :=
  letI := Classical.propDecidable
  decide (∀ i ∈ Finset.Icc 1 (Nat.sqrt n), rubinsteinG n i H = true)

def claim_1 : Prop :=
  ∀ n : ℕ, Even n → IsSquare n →
    2 * blockSensitivity (rubinsteinF n) n = (sensitivity (rubinsteinF n) n) ^ 2 ∧
    (sensitivity (rubinsteinF n) n) ^ 2 = n

end Audit.A2940s3
