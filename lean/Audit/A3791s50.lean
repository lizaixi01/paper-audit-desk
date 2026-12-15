import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3791s50

def CodeFullRank (F : Type) [Field F] (k n : ℕ) (c : Fin n → (Fin k → F)) : Prop :=
  Submodule.span F (Set.range c) = ⊤

def CodeDistance (F : Type) [Field F] (k n d : ℕ) (c : Fin n → (Fin k → F)) : Prop :=
  ∀ S : Finset (Fin n), Submodule.span F (c '' ↑S) ≠ ⊤ → S.card ≤ n - d

def CodeInfoLocality (F : Type) [Field F] (k n r : ℕ) (c : Fin n → (Fin k → F)) : Prop :=
  ∃ I : Finset (Fin n), Submodule.span F (c '' ↑I) = ⊤ ∧
    ∀ i ∈ I, ∃ R : Finset (Fin n), R.card ≤ r ∧ i ∉ R ∧
      c i ∈ Submodule.span F (c '' ↑R)

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k r d : ℕ)
    (c : Fin n → (Fin k → F)),
    CodeFullRank F k n c →
    CodeDistance F k n d c →
    CodeInfoLocality F k n r c →
    ¬ r ∣ k →
    ∃ (n' k' : ℕ) (c' : Fin n' → (Fin k' → F)),
      k < k' ∧ n' - k' = n - k ∧
      CodeFullRank F k' n' c' ∧
      CodeDistance F k' n' d c' ∧
      CodeInfoLocality F k' n' r c'

end Audit.A3791s50
