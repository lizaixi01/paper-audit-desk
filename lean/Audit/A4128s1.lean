import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4128s1

noncomputable def activate {n : ℕ} (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => max (u i) 0

noncomputable def pool {n : ℕ} (W : ℝ →ₗ[ℝ] (Fin n → ℝ)) (X : Multiset ℝ) :
    Fin n → ℝ := (X.map fun x => activate (W x)).sum

def claim_1 : Prop :=
  ∃ X Y : Multiset ℝ, X ≠ Y ∧
    ∀ (n : ℕ) (W : ℝ →ₗ[ℝ] (Fin n → ℝ)), pool W X = pool W Y

end Audit.A4128s1
