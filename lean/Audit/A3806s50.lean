import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s50

def LocAtMostVec {F : Type} [Field F] {n k : ℕ} (C : Fin n → Fin k → F) (i : Fin n) (r : ℕ) : Prop :=
  ∃ t : ℕ, ∃ _ : t ≤ r, ∃ R : Finset (Fin n), ∃ _ : R.card = t,
    ∃ coeff : Fin n → F, C i = ∑ j ∈ R, coeff j • C j

def HasFullRank {F : Type} [Field F] {n k : ℕ} (C : Fin n → Fin k → F) : Prop :=
  Submodule.span F (Set.range C) = ⊤

def HasDistance {F : Type} [Field F] {n k : ℕ} (C : Fin n → Fin k → F) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n),
    ((Module.finrank F ↥(Submodule.span F (C '' ↑S)) : ℤ) ≤ (k : ℤ) - 1) →
    (S.card : ℤ) ≤ (n : ℤ) - (d : ℤ)

def HasInformationLocality {F : Type} [Field F] {n k : ℕ} (C : Fin n → Fin k → F) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n),
    Submodule.span F (C '' ↑I) = ⊤ ∧
    ∀ i ∈ I, LocAtMostVec C i r

def IsRDCode {F : Type} [Field F] {n k : ℕ} (C : Fin n → Fin k → F) (r d : ℕ) : Prop :=
  HasFullRank C ∧ HasDistance C d ∧ HasInformationLocality C r

def IsOptimalRDCode {F : Type} [Field F] {n k : ℕ} (C : Fin n → Fin k → F) (r d : ℕ) : Prop :=
  IsRDCode C r d ∧
    (n : ℤ) - (k : ℤ) = ((k + r - 1) / r : ℤ) + (d : ℤ) - 2

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n k d r : ℕ) (C : Fin n → Fin k → F),
    0 < r →
    IsOptimalRDCode C r d →
    ¬ r ∣ k →
    ∃ k' : ℕ, ∃ n' : ℕ,
      k < k' ∧
      (n' : ℤ) - (k' : ℤ) = (n : ℤ) - (k : ℤ) ∧
      ∃ C' : Fin n' → Fin k' → F, IsRDCode C' r d

end Audit.A3806s50
