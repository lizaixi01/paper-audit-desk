import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A2227

def lowerPart (n : ℕ) := (n-1)/2
def upperPart (n : ℕ) := n/2

def claim_1 : Prop := ∃ radius : ℕ → ℕ → ℕ,
  ∀ s t n : ℕ, 1≤s → s≤t → s+t=n-5 →
    (radius (lowerPart n) (upperPart n) = radius (s+2) (t+2) ↔
      (s,t)=(lowerPart n,upperPart n))

theorem refute_claim_1 : ¬ claim_1 := by
  rintro ⟨radius,h⟩
  have equal := h 1 1 7 (by decide) (by decide) (by decide)
  have bad : (1,1) = (lowerPart 7,upperPart 7) := equal.mp rfl
  exact (by decide +kernel : (1,1) ≠ (lowerPart 7,upperPart 7)) bad

end Audit.A2227
