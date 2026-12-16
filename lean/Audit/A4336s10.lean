import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4336s10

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
  ∀ (V W : Type) [Fintype V] [Fintype W] (E : V → V → Prop),
    (∀ x, ¬ E x x) → ∀ (f : W ↪ V) (i : Fin (Fintype.card W)),
      let t := Fintype.card V - Fintype.card W
      let h := Fintype.card_le_of_injective f f.injective
      let μ := hs (fun x y => E (f x) (f y)) i
      hs E ⟨i.val,by omega⟩ ≥ μ ∧ μ ≥ hs E ⟨i.val + t,by omega⟩

end Audit.A4336s10
