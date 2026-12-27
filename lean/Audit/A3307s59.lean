import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s59

def shiftSet (S : Finset ℕ) (m : ℕ) : Finset ℕ :=
  S.image (fun n => n + m)

def symmDiffCard (S T : Finset ℕ) : ℕ :=
  (S ∪ T).card - (S ∩ T).card

def IsFolner (Φ : ℕ → Finset ℕ) : Prop :=
  (∀ N : ℕ, 0 < (Φ N).card) ∧
    ∀ m : ℕ,
      Filter.Tendsto
        (fun N : ℕ =>
          (symmDiffCard (shiftSet (Φ N) m) (Φ N) : ℝ) / ((Φ N).card : ℝ))
        Filter.atTop (nhds 0)

noncomputable def avgSq (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (N : ℕ) : ℝ :=
  ((Φ N).sum (fun n => ‖f n‖ ^ 2)) / ((Φ N).card : ℝ)

noncomputable def besNorm (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (avgSq Φ f) Filter.atTop)

def BesNormFinite (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, avgSq Φ f N ≤ C

noncomputable def avgInner (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) (N : ℕ) : ℂ :=
  ((Φ N).sum (fun n => f n * star (h n))) / ((Φ N).card : ℂ)

def HasInnerProduct (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) (z : ℂ) : Prop :=
  Filter.Tendsto (avgInner Φ f h) Filter.atTop (nhds z)

def claim_1 : Prop :=
  ∀ (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ),
    IsFolner Φ →
    BesNormFinite Φ f →
    BesNormFinite Φ h →
    ∀ z : ℂ,
      HasInnerProduct Φ f h z →
      ‖z‖ ≤ besNorm Φ f * besNorm Φ h

end Audit.A3307s59
