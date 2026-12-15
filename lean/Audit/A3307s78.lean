import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s78

noncomputable def folnerAvgSq (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, ‖f n‖ ^ 2

noncomputable def besSeminorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (folnerAvgSq Φ f) Filter.atTop)

noncomputable def isFolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N : ℕ => ((((Φ N).image (fun n : ℕ => n + m) \ Φ N) ∪ (Φ N \ (Φ N).image (fun n : ℕ => n + m))).card : ℝ) / ((Φ N).card : ℝ))
    Filter.atTop (nhds 0)

def inL2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  BddAbove (Set.range (folnerAvgSq Φ f))

noncomputable def isCauchyBes (Φ : ℕ → Finset ℕ) (fs : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ j k : ℕ, N₀ ≤ j → N₀ ≤ k →
    besSeminorm Φ (fun n : ℕ => fs k n - fs j n) ≤ ε

noncomputable def completeBes (Φ : ℕ → Finset ℕ) : Prop :=
  ∀ fs : ℕ → ℕ → ℂ, (∀ j : ℕ, inL2 Φ (fs j)) → isCauchyBes Φ fs →
    ∃ f : ℕ → ℂ, inL2 Φ f ∧ Filter.Tendsto
      (fun j : ℕ => besSeminorm Φ (fun n : ℕ => f n - fs j n))
      Filter.atTop (nhds 0)

def claim_1 : Prop :=
  ∃ Φ : ℕ → Finset ℕ, isFolnerSeq Φ ∧ ¬ completeBes Φ

end Audit.A3307s78
