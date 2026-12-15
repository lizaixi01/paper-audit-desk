import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s9

noncomputable def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F],
  ∀ (k n d r : ℕ),
  2 < d → d < r + 3 → r ∣ k → n = k + k / r + d - 2 →
  ¬ ∃ (c : Fin n → Fin k → F),
    Submodule.span F (Set.range c) = ⊤ ∧
    (∀ S : Finset (Fin n),
      Submodule.span F (c '' (S : Set (Fin n))) ≠ ⊤ → S.card ≤ n - d) ∧
    (∀ i : Fin n, ∃ R : Finset (Fin n),
      i ∉ R ∧ R.card ≤ r ∧
      c i ∈ Submodule.span F (c '' (R : Set (Fin n))))

end Audit.A3755s9
