import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4336s13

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

def oriented (E : V → V → Prop) : Prop := ∀ x y, E x y → ¬E y x

def switchedTrans [Fintype V] (E : V → V → Prop) :=
  ∃ (f : V ≃ Fin (Fintype.card V)) (S : Set V),
    ∀ x y, E x y ↔ if (x ∈ S ↔ y ∈ S) then f x < f y else f y < f x

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (E : V → V → Prop), oriented E →
    ∀ h : 0 < Fintype.card V,
      let z := Real.cot (Real.pi / (2 * (Fintype.card V : ℝ)))
      hs E ⟨0,h⟩ ≤ z ∧ (hs E ⟨0,h⟩ = z ↔ switchedTrans E)

end Audit.A4336s13
