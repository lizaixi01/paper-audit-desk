import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s18

abbrev F3 (N : ℕ) := Fin N → ZMod 3

noncomputable def samples {N : ℕ} (Δ : Finset (F3 N)) (d : ℕ) :
    Finset (Finset (F3 N)) := by
  classical
  exact Δ.powersetCard d

def nullityAtLeast {N : ℕ} (S : Finset (F3 N)) (d k : ℕ) : Prop :=
  S.card = d ∧
    (Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (S : Set (F3 N))) : ℤ) +
      (k : ℤ) ≤ (d : ℤ)

noncomputable def badSamples {N : ℕ} (Δ : Finset (F3 N)) (d k : ℕ) :
    Finset (Finset (F3 N)) := by
  classical
  exact (samples Δ d).filter (fun S => nullityAtLeast S d k)

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N d k : ℕ) (Δ : Finset (F3 N)),
      ((badSamples Δ d k).card : ℝ) ≤
        C * (1 / 2 : ℝ) ^ k * (samples Δ d).card

end Audit.A3490s18
