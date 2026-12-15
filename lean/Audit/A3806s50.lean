import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s50

def PrintedLocality {K : Type*} [Field K] {k n : ℕ}
    (C : Fin n → (Fin k → K)) (r : ℕ) : Prop :=
  ∃ R : Finset (Fin n), R.card = r ∧
    ∀ i : Fin n, C i ∈ Submodule.span K (C '' (R : Set (Fin n)))

def PrintedInformationLocality {K : Type*} [Field K] {k n : ℕ}
    (C : Fin n → (Fin k → K)) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n), I.card = k ∧
    Module.finrank K (Submodule.span K (C '' (I : Set (Fin n)))) = k ∧
    ∀ i ∈ I, C i ∈
      Submodule.span K (C '' {j : Fin n | j ≠ i})

def PrintedDistance {K : Type*} [Field K] {k n : ℕ}
    (C : Fin n → (Fin k → K)) (d : ℕ) : Prop :=
  Module.finrank K (Submodule.span K (Set.range C)) = k ∧
  ∀ S : Finset (Fin n),
    Module.finrank K (Submodule.span K (C '' (S : Set (Fin n)))) ≤ k - 1 →
      S.card ≤ n - d

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] (n k r d : ℕ) (C : Fin n → (Fin k → K)),
    0 < r → 0 < k → ¬ r ∣ k →
    PrintedInformationLocality C r →
    PrintedDistance C d →
    ∃ (n' k' : ℕ) (C' : Fin n' → (Fin k' → K)),
      k < k' ∧
      n - k = n' - k' ∧
      (n' - k' : ℕ) = (k + r - 1) / r + (d - 2 : ℕ) →
      PrintedInformationLocality C' r ∧
      PrintedDistance C' d

end Audit.A3806s50
