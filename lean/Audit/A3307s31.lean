import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s31

noncomputable def PhiSeq : ℕ → Finset ℕ := fun N => Finset.Ico (2^N) (2^N + N)

noncomputable def fEx (n : ℕ) : ℂ :=
  if 2 ^ (Nat.log 2 n) = n then (Real.sqrt (Nat.log 2 n : ℝ) : ℂ) else 0

noncomputable def besSeminorm (Φ : ℕ → Finset ℕ) (g : ℕ → ℂ) : ℝ :=
  Real.sqrt (sSup {r | ∃ᶠ N in Filter.atTop, r = (((Φ N).card : ℝ)⁻¹) * ∑ n ∈ Φ N, ‖g n‖^2})

def InL2Phi (Φ : ℕ → Finset ℕ) (g : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, besSeminorm Φ g ≤ C

def BoundedFn (g : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ‖g n‖ ≤ C

def ApproximableByBounded (Φ : ℕ → Finset ℕ) (g : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ h : ℕ → ℂ, BoundedFn h ∧ besSeminorm Φ (fun n => g n - h n) < ε

noncomputable def truncFn (k : ℕ) : ℕ → ℂ :=
  fun n => if ‖fEx n‖ ≤ (k : ℝ) then fEx n else 0

noncomputable def claim_1 : Prop :=
  InL2Phi PhiSeq fEx ∧
  (∀ N : ℕ, 1 ≤ N → (1 / (N : ℝ)) * ∑ n ∈ PhiSeq N, ‖fEx n‖ ^ 2 = 1) ∧
  ¬ ApproximableByBounded PhiSeq fEx ∧
  Filter.Tendsto (fun k : ℕ => besSeminorm PhiSeq (truncFn k)) Filter.atTop (nhds 0)

end Audit.A3307s31
