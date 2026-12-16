import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s57

open Filter Finset

noncomputable def FolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N, (Φ N).Nonempty) ∧
  (∀ m : ℕ, Tendsto
    (fun N =>
      (((Φ N).image (fun n => n + m) \ Φ N) ∪
        (Φ N \ (Φ N).image (fun n => n + m))).card /
        (Φ N).card : ℕ → ℝ)
    atTop (nhds 0))

noncomputable def besAvg (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, ‖f n‖ ^ 2) / (Φ N).card

noncomputable def besSeminorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (fun N => besAvg Φ f N) atTop)

def besFinite (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ᶠ N in atTop, besAvg Φ f N ≤ B

def IsBesSeminorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  besFinite Φ f ∧
  0 ≤ besSeminorm Φ f ∧
  (∀ c : ℂ, besFinite Φ (fun n => c * f n) ∧
    besSeminorm Φ (fun n => c * f n) = ‖c‖ * besSeminorm Φ f) ∧
  (∀ h : ℕ → ℂ, besFinite Φ h →
    besSeminorm Φ (fun n => f n + h n) ≤
      besSeminorm Φ f + besSeminorm Φ h)

def BesSeminormOn (Φ : ℕ → Finset ℕ) : Prop :=
  ∀ f : ℕ → ℂ, besFinite Φ f → IsBesSeminorm Φ f

def claim_1 : Prop :=
  ∀ Φ : ℕ → Finset ℕ, FolnerSeq Φ →
    (∀ f h : ℕ → ℂ, besFinite Φ f → besFinite Φ h →
      (∀ N : ℕ,
        Real.sqrt (∑ n ∈ Φ N, ‖f n + h n‖ ^ 2) ≤
          Real.sqrt (∑ n ∈ Φ N, ‖f n‖ ^ 2) +
            Real.sqrt (∑ n ∈ Φ N, ‖h n‖ ^ 2)) ∧
      besSeminorm Φ (fun n => f n + h n) ≤
        besSeminorm Φ f + besSeminorm Φ h) ∧
    BesSeminormOn Φ

end Audit.A3307s57
