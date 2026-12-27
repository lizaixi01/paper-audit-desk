import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3109s14

open scoped ContinuousFunctionalCalculus

noncomputable def opPow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (A : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  cfc (fun x : ℝ => Real.rpow x t) A

noncomputable def opGeomMean {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (v : ℝ) (A B : H →L[ℂ] H) : H →L[ℂ] H :=
  opPow A (1 / 2) *
    opPow (opPow A (-(1 / 2)) * B * opPow A (-(1 / 2))) v *
    opPow A (1 / 2)

noncomputable def opArithMean {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (v : ℝ) (A B : H →L[ℂ] H) : H →L[ℂ] H :=
  (((1 - v : ℝ) : ℂ) • A + (v : ℂ) • B)

noncomputable def genExp (r x : ℝ) : ℝ :=
  Real.rpow (1 + r * x) (1 / r)

noncomputable def kantorovich (h : ℝ) : ℝ :=
  (h + 1) ^ (2 : ℕ) / (4 * h)

noncomputable def claim_1 : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]
    (v r : ℝ) (A B : H →L[ℂ] H) (m m' M' M : ℝ),
    0 ≤ v → v ≤ 1 → 0 < r → r ≤ 1 →
    (0 : H →L[ℂ] H) < A → (0 : H →L[ℂ] H) < B →
    ((0 < m ∧ (m : ℂ) • (1 : H →L[ℂ] H) ≤ A ∧
      A ≤ (m' : ℂ) • (1 : H →L[ℂ] H) ∧ m' < M' ∧
      (M' : ℂ) • (1 : H →L[ℂ] H) ≤ B ∧
      B ≤ (M : ℂ) • (1 : H →L[ℂ] H)) ∨
     (0 < m ∧ (m : ℂ) • (1 : H →L[ℂ] H) ≤ B ∧
      B ≤ (m' : ℂ) • (1 : H →L[ℂ] H) ∧ m' < M' ∧
      (M' : ℂ) • (1 : H →L[ℂ] H) ≤ A ∧
      A ≤ (M : ℂ) • (1 : H →L[ℂ] H))) →
    let h : ℝ := M / m
    let h' : ℝ := M' / m'
    opArithMean v A B ≤
      ((genExp r (4 * v * (1 - v) * (kantorovich h - 1)) : ℝ) : ℂ) •
        opGeomMean v A B

end Audit.A3109s14
