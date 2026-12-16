import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s6

noncomputable def embFin {n : ℕ} (s : Finset (Fin n)) : Fin s.card → Fin n :=
  fun i => s.orderEmbOfFin rfl i

noncomputable def subFin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) :
    Matrix (Fin s.card) (Fin s.card) ℝ :=
  A.submatrix (embFin s) (embFin s)

noncomputable def crossFin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : Finset (Fin n)) :
    Matrix (Fin s.card) (Fin t.card) ℝ :=
  A.submatrix (embFin s) (embFin t)

noncomputable def schurComp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (β : Finset (Fin n)) :
    Matrix (Fin βᶜ.card) (Fin βᶜ.card) ℝ :=
  subFin A βᶜ - crossFin A βᶜ β * (subFin A β)⁻¹ * crossFin A β βᶜ

noncomputable def lam {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (r : ℕ) : ℝ :=
  if h : A.IsHermitian then
    if hr : 1 ≤ r ∧ r ≤ m then h.eigenvalues ⟨m - r, by omega⟩ else 0
  else 0

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    A.IsHermitian → A.PosSemidef →
    ∀ (β : Finset (Fin n)),
      β.Nonempty → β ≠ Finset.univ → (subFin A β).det ≠ 0 →
      ∀ (r : ℕ), 1 ≤ r → r ≤ n - β.card →
        lam A r ≤ lam (schurComp A β) r ∧
        lam (schurComp A β) r ≤ lam (subFin A βᶜ) r ∧
        lam (subFin A βᶜ) r ≤ lam A (r + β.card)

end Audit.A3629s6
