import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4336s16

open Matrix Finset
open scoped Classical

variable {V W : Type}

noncomputable def herm (E : V → V → Prop) : Matrix V V ℂ := fun u v =>
  if E u v then (if E v u then 1 else Complex.I)
  else if E v u then -Complex.I else 0

noncomputable def hs [Fintype V] (E : V → V → Prop) : Fin (Fintype.card V) → ℝ :=
  Matrix.IsHermitian.eigenvalues₀ (A:=herm E) (by
    ext u v
    rw [conjTranspose_apply]
    by_cases h : E u v <;> by_cases k : E v u <;> simp [herm,h,k])

noncomputable def rad [Fintype V] (H : Matrix V V ℂ) : ℝ :=
  sSup {r : ℝ | ∃ z ∈ H.charpoly.roots, ‖z‖ = r}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (E : V → V → Prop), (∀ x, ¬ E x x) →
    ∀ h : 0 < Fintype.card V,
      hs E ⟨0,h⟩ ≤ rad (herm E) ∧ rad (herm E) ≤ 3 * hs E ⟨0,h⟩

end Audit.A4336s16
