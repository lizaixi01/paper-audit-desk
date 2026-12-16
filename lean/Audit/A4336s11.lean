import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4336s11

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

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (E : V → V → Prop), (∀ x, ¬ E x x) →
    ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬(E x y ∧ E y x)) →
      (S.card + 1) / 2 ≤ (univ.filter fun i => 0 ≤ hs E i).card ∧
      (S.card + 1) / 2 ≤ (univ.filter fun i => hs E i ≤ 0).card

end Audit.A4336s11
