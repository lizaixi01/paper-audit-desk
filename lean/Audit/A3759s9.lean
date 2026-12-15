import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s9

def codeWeight {F : Type} [Field F] [DecidableEq F] {n k : ℕ} (c : Fin n → Fin k → F) (x : Fin k → F) : ℕ :=
  (Finset.univ.filter fun a => (∑ i, c a i * x i) ≠ 0).card

def IsLinCode {F : Type} [Field F] [DecidableEq F] (n k d : ℕ) (c : Fin n → Fin k → F) : Prop :=
  Function.Injective c ∧ Submodule.span F (Set.range c) = ⊤ ∧
    (∀ x : Fin k → F, x ≠ 0 → d ≤ codeWeight c x) ∧
    (∃ x : Fin k → F, x ≠ 0 ∧ codeWeight c x = d)

def HasLocality {F : Type} [Field F] {n k : ℕ} (r : ℕ) (c : Fin n → Fin k → F) : Prop :=
  ∀ i, ∃ R : Finset (Fin n), i ∉ R ∧ R.card ≤ r ∧
    c i ∈ Submodule.span F (c '' (R : Set (Fin n)))

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n k d r : ℕ) (c : Fin n → Fin k → F),
    2 < d → d < r + 3 → r ∣ k → n = k + k / r + (d - 2) →
    IsLinCode n k d c → ¬ HasLocality r c

end Audit.A3759s9
