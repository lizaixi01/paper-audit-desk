import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3858s9

def HasLocalityR (F : Type*) [Field F] (n k r : ℕ) (C : Fin n → (Fin k → F)) : Prop :=
  ∀ i : Fin n, ∃ R : Finset (Fin n), i ∉ R ∧ R.card ≤ r ∧
    ∃ a : Fin n → F, C i = ∑ j ∈ R, a j • C j

def HasDistanceD (F : Type*) [Field F] (n k d : ℕ) (C : Fin n → (Fin k → F)) : Prop :=
  ∀ S : Finset (Fin n),
    (Module.finrank F (Submodule.span F (C '' (S : Set (Fin n)))) : ℤ) ≤ (k : ℤ) - 1 →
    (S.card : ℤ) ≤ (n : ℤ) - (d : ℤ)

def IsNKDC (F : Type*) [Field F] [Finite F] (n k d r : ℕ) (C : Fin n → (Fin k → F)) : Prop :=
  Function.Injective C ∧
  Submodule.span F (Set.range C) = ⊤ ∧
  HasDistanceD F n k d C ∧
  HasLocalityR F n k r C

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Finite F] (n k d r : ℕ),
    2 < d → d < r + 3 → r ∣ k → (n : ℤ) = (k : ℤ) + (k / r : ℤ) + (d : ℤ) - 2 →
    ∀ C : Fin n → (Fin k → F), ¬ IsNKDC F n k d r C

end Audit.A3858s9
