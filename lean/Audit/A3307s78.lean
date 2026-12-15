import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s78

def FolnerSeq : Type := ℕ → Finset ℕ

def translatedFinset (s : Finset ℕ) (m : ℕ) : Finset ℕ :=
  s.image (fun n => n + m)

def symmDiffCard (s t : Finset ℕ) : ℕ :=
  ((s \ t) ∪ (t \ s)).card

noncomputable def symmDiffRatio (s t : Finset ℕ) : ℝ :=
  (symmDiffCard s t : ℝ) / (s.card : ℝ)

def IsFolnerSeq (Φ : FolnerSeq) : Prop :=
  (∀ n, (Φ n).Nonempty) ∧
  ∀ m : ℕ,
    Filter.Tendsto (fun n => symmDiffRatio (translatedFinset (Φ n) m) (Φ n))
      Filter.atTop (nhds 0)

noncomputable def avgSq (Φ : FolnerSeq) (f : ℕ → ℂ) (n : ℕ) : ℝ :=
  ((Φ n).sum (fun k => ‖f k‖ ^ 2)) / (Φ n).card

noncomputable def besSeminorm (Φ : FolnerSeq) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (Filter.limsup (fun n => avgSq Φ f n) Filter.atTop)

def lp2 (Φ : FolnerSeq) : Set (ℕ → ℂ) :=
  {f | ∃ C : ℝ, ∀ n, avgSq Φ f n ≤ C}

def IsCauchyAlong (Φ : FolnerSeq) (s : ℕ → (ℕ → ℂ)) : Prop :=
  (∀ j, s j ∈ lp2 Φ) ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k →
    besSeminorm Φ (s j - s k) ≤ ε

def IsCompleteAlong (Φ : FolnerSeq) : Prop :=
  ∀ s : ℕ → (ℕ → ℂ), IsCauchyAlong Φ s →
    ∃ f : ℕ → ℂ, f ∈ lp2 Φ ∧
      Filter.Tendsto (fun j => besSeminorm Φ (s j - f))
        Filter.atTop (nhds 0)

def claim_1 : Prop :=
  ∃ Φ : FolnerSeq, IsFolnerSeq Φ ∧ ¬ IsCompleteAlong Φ

end Audit.A3307s78
