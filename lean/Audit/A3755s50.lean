import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s50

def LocLe {F : Type} [Field F] {n k : ℕ} (C : Fin n → Fin k → F) (r : ℕ) (i : Fin n) : Prop :=
  ∃ R : Finset (Fin n), ∃ μ : Fin n → F, R.card ≤ r ∧ C i = ∑ j ∈ R, μ j • C j

def HasInfoLoc {F : Type} [Field F] {n k : ℕ} (C : Fin n → Fin k → F) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n), Submodule.span F (C '' (I : Set (Fin n))) = ⊤ ∧ ∀ i ∈ I, LocLe C r i

def HasDist {F : Type} [Field F] {n k : ℕ} (C : Fin n → Fin k → F) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), Module.finrank F (Submodule.span F (C '' (S : Set (Fin n)))) ≤ k - 1 → S.card ≤ n - d

def IsCode {F : Type} [Field F] {n k : ℕ} (C : Fin n → Fin k → F) (d r : ℕ) : Prop :=
  Submodule.span F (Set.range C) = ⊤ ∧ HasInfoLoc C r ∧ HasDist C d

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k d r : ℕ),
    0 < k → 0 < r → 0 < d → k ≤ n → d ≤ n →
    ∀ C : Fin n → Fin k → F, IsCode C d r →
    ¬ r ∣ k →
    ∃ n' k' : ℕ, k < k' ∧ r ∣ k' ∧ n' - k' = n - k ∧
      (k + r - 1) / r = (k' + r - 1) / r ∧
      ∃ C' : Fin n' → Fin k' → F, IsCode C' d r

end Audit.A3755s50
