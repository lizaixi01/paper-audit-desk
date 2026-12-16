import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3836s57

def FullRank (n k : ℕ) (F : Type*) [Field F] (c : Fin n → Fin k → F) : Prop :=
  Submodule.span F (Set.range c) = ⊤

def HasLocalityLE (n k r : ℕ) (F : Type*) [Field F] (c : Fin n → Fin k → F) (i : Fin n) : Prop :=
  ∃ R : Finset (Fin n), R.card ≤ r ∧ (∀ j ∈ R, j ≠ i) ∧
    ∃ coeff : Fin n → F, c i = ∑ j ∈ R, coeff j • c j

def HasInformationLocality (n k r : ℕ) (F : Type*) [Field F] (c : Fin n → Fin k → F) : Prop :=
  ∃ I : Finset (Fin n), Submodule.span F (c '' ↑I) = ⊤ ∧
    ∀ i ∈ I, HasLocalityLE n k r F c i

def HasDistance (n k d : ℕ) (F : Type*) [Field F] (c : Fin n → Fin k → F) : Prop :=
  ∀ S : Finset (Fin n),
    (Module.finrank F (Submodule.span F (c '' ↑S)) : ℤ) ≤ (k : ℤ) - 1 →
    (S.card : ℤ) ≤ (n : ℤ) - (d : ℤ)

def IsHyperedge (n k r : ℕ) (F : Type*) [Field F] (c : Fin n → Fin k → F) (S : Finset (Fin n)) : Prop :=
  S.card ≤ r + 1 ∧ ∃ coeff : Fin n → F, (∀ i ∈ S, coeff i ≠ 0) ∧
    ∑ i ∈ S, coeff i • c i = 0

def StrongStructure (n k r : ℕ) (F : Type*) [Field F] (c : Fin n → Fin k → F) : Prop :=
  ∀ S : Finset (Fin n), IsHyperedge n k r F c S → S.card = r + 1 ∧
    ∀ T : Finset (Fin n), IsHyperedge n k r F c T → S = T ∨ Disjoint S T

def OptimalEquality (n k d r : ℕ) : Prop :=
  (n : ℤ) = (k : ℤ) + ((k / r : ℕ) : ℤ) + (d : ℤ) - 2

def claim_1 : Prop :=
  ∀ (n k d r : ℕ) (F : Type*) [Field F] [Fintype F],
    d < r + 3 → r ∣ k → r < k → 0 < r → 0 < k →
    (∃ c : Fin n → Fin k → F,
      FullRank n k F c ∧ HasDistance n k d F c ∧
      HasInformationLocality n k r F c ∧ OptimalEquality n k d r ∧
      StrongStructure n k r F c) →
    r < d + 3

end Audit.A3836s57
