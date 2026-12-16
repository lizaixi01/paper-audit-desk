import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s76

def FolnerSeq (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, (Φ N).Nonempty) ∧
  ∀ m : ℕ, Filter.Tendsto
    (fun N : ℕ => (((Φ N).image (fun x : ℕ => x + m) \ Φ N) ∪ (Φ N \ (Φ N).image (fun x : ℕ => x + m))).card / (Φ N).card : ℕ → ℝ)
    Filter.atTop (nhds 0)

noncomputable def avgSq (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  (∑ n ∈ Φ N, (‖f n‖) ^ 2) / ((Φ N).card : ℝ)

noncomputable def besSeminormSq (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Filter.limsup (avgSq Φ f) Filter.atTop

def InL2 (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, avgSq Φ f N ≤ C

noncomputable def innerSeq (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) (N : ℕ) : ℂ :=
  ((Φ N).card : ℂ)⁻¹ * ∑ n ∈ Φ N, f n * star (h n)

def IsCauchyAlong (Φ : ℕ → Finset ℕ) (seq : ℕ → ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k →
    besSeminormSq Φ (seq k - seq j) ≤ ε

def claim_1 : Prop :=
  ∃ Φ : ℕ → Finset ℕ, FolnerSeq Φ ∧
    (∃ f : ℕ → ℂ, InL2 Φ f ∧ f ≠ 0 ∧ besSeminormSq Φ f = 0) ∧
    (∃ f h : ℕ → ℂ, InL2 Φ f ∧ InL2 Φ h ∧ ¬ ∃ z : ℂ, Filter.Tendsto (innerSeq Φ f h) Filter.atTop (nhds z)) ∧
    ¬ ∀ seq : ℕ → ℕ → ℂ, (∀ j : ℕ, InL2 Φ (seq j)) → IsCauchyAlong Φ seq →
      ∃ f : ℕ → ℂ, InL2 Φ f ∧ Filter.Tendsto (fun j : ℕ => besSeminormSq Φ (seq j - f)) Filter.atTop (nhds 0)

end Audit.A3307s76
