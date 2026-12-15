import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2861s3

def HasMonochromaticProgression (ell : ℕ) : Prop :=
  ∀ (r : ℕ) (C : Fin r → ℕ),
    ∃ (i : Fin r) (a d : ℕ),
      ∀ j : ℕ, j < ell → C i = a + j * d

def HasProgressionUltrafilter (ell : ℕ) : Prop :=
  ∃ W : Ultrafilter (ℕ × ℕ),
    ∀ j : ℕ, j < ell →
      W.map (fun p : ℕ × ℕ => p.1 + j * p.2) =
        W.map (fun p : ℕ × ℕ => p.1 + 0 * p.2)

def claim_1 : Prop :=
  ∀ ell : ℕ, HasMonochromaticProgression ell ↔ HasProgressionUltrafilter ell

end Audit.A2861s3
