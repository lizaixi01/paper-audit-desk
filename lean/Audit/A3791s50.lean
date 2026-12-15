import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3791s50

def FullRank {F : Type*} [Field F] {n k : ℕ} (pt : Fin n → Fin k → F) : Prop :=
  Submodule.span F (Set.range pt) = ⊤

def HasDistance {F : Type*} [Field F] {n k : ℕ} (d : ℕ) (pt : Fin n → Fin k → F) : Prop :=
  ∀ S : Finset (Fin n),
    Module.finrank F (Submodule.span F (pt '' ((S : Set (Fin n))))) < k →
    (S.card : ℤ) ≤ (n : ℤ) - (d : ℤ)

def IsLinearCode {F : Type*} [Field F] {n k : ℕ} (d : ℕ) (pt : Fin n → Fin k → F) : Prop :=
  FullRank pt ∧ HasDistance d pt

def HasInformationLocality {F : Type*} [Field F] {n k : ℕ} (r : ℕ) (pt : Fin n → Fin k → F) : Prop :=
  ∃ I : Finset (Fin n),
    Submodule.span F (pt '' ((I : Set (Fin n)))) = ⊤ ∧
    ∀ i ∈ I, ∃ R : Finset (Fin n),
      i ∉ R ∧ R.card ≤ r ∧
      pt i ∈ Submodule.span F (pt '' ((R : Set (Fin n))))

def IsOptimal (n k d r : ℕ) : Prop :=
  (n : ℤ) - (k : ℤ) = (((k + r - 1) / r : ℕ) : ℤ) + (d : ℤ) - 2

def claim_1 : Prop :=
  ∃ B : ℕ, ∀ (F : Type*) [Field F] [Fintype F], B ≤ Fintype.card F →
    ∀ n k d r : ℕ, 0 < r → 0 < k → ¬ (r ∣ k) →
      ∀ pt : Fin n → Fin k → F,
        IsLinearCode d pt → HasInformationLocality r pt → IsOptimal n k d r →
        ∃ k' n' : ℕ, ∃ pt' : Fin n' → Fin k' → F,
          k < k' ∧
          ((n' : ℤ) - (k' : ℤ) = (n : ℤ) - (k : ℤ)) ∧
          IsLinearCode d pt' ∧ HasInformationLocality r pt'

end Audit.A3791s50
