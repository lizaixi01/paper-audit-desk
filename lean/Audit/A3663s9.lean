import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3663s9

noncomputable def wtVec {F : Type} [Field F] {n : ℕ} (x : Fin n → F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => x i ≠ 0)).card

noncomputable def hasMinDist {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (d : ℕ) : Prop :=
  (∀ x ∈ C, x ≠ 0 → d ≤ wtVec x) ∧ ∃ x ∈ C, wtVec x = d

noncomputable def hasLocality {F : Type} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (r : ℕ) : Prop :=
  ∀ i : Fin n, ∃ (R : Finset (Fin n)) (lam : Fin n → F),
    R.card ≤ r ∧ i ∉ R ∧ ∀ x ∈ C, x i = ∑ j ∈ R, lam j * x j

noncomputable def claim_1 : Prop :=
  ∀ (n k d r : ℕ) (F : Type) [Field F],
    2 < d → d < r + 3 → r ∣ k → n = k + k / r + (d - 2) →
      ¬ ∃ C : Submodule F (Fin n → F),
        Module.finrank F C = k ∧ hasMinDist C d ∧ hasLocality C r

end Audit.A3663s9
