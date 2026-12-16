import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s27

def additiveTuples (N m : ℕ) (S : Finset (Fin N → ZMod 3)) : ℕ :=
  Fintype.card
    {t : Fin (m + m) → S //
      (∑ i : Fin m, (t (Fin.castAdd m i)).val) =
        ∑ i : Fin m, (t (Fin.natAdd m i)).val}

def claim_1 : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (S : Finset (Fin N → ZMod 3)) (d k : ℕ),
      S.card = d →
      Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (S : Set (Fin N → ZMod 3))) = d - k →
      (additiveTuples N m S : ℝ) ≤ C * (k : ℝ) ^ (2 * m)

end Audit.A3490s27
