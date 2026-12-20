import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3351s3

open Finset

noncomputable def rootPhase (q : ℕ) (a b : Fin q) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((a.val : ℤ) - b.val : ℤ) : ℂ) / (q : ℂ))

noncomputable def correlation (q N L : ℕ)
    (A B : Fin N → Fin L → Fin q) (shift : ℤ) : ℂ :=
  ∑ row : Fin N, ∑ i : Fin L, ∑ j : Fin L,
    if (j.val : ℤ) = (i.val : ℤ) + shift then rootPhase q (A row i) (B row j) else 0

def ZFamily (q M N L Z : ℕ) (A : Fin M → Fin N → Fin L → Fin q) : Prop :=
  ∀ i j : Fin M, ∀ shift : ℤ,
    shift.natAbs < Z →
    correlation q N L (A i) (A j) shift =
      if i = j ∧ shift = 0 then (N : ℂ) * L else 0

def claim_1 : Prop :=
  ∀ q M N L Z : ℕ, 0 < q → 0 < M → 0 < N → 0 < L → 0 < Z →
    ∀ A : Fin M → Fin N → Fin L → Fin q, ZFamily q M N L Z A →
      M ≤ N * (L / Z)

end Audit.A3351s3
