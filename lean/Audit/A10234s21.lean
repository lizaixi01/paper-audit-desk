import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s21

def scalarProduct (d : ℕ) (x y : Fin d → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin d)).sum (fun i => x i * y i)

noncomputable def euclidNorm (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  Real.sqrt ((Finset.univ : Finset (Fin d)).sum (fun i => x i ^ 2))

noncomputable def c (d : ℕ) : ℝ :=
  Real.pi ^ (((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)

noncomputable def annulus (d : ℕ) (ε : ℝ) : Set (Fin d → ℝ) :=
  {t | ε ≤ euclidNorm d t ∧ euclidNorm d t ≤ ε⁻¹}

noncomputable def restrictedIntegral (d : ℕ) (ε : ℝ)
    (f : (Fin d → ℝ) → ℂ) : ℂ :=
  MeasureTheory.integral MeasureTheory.volume (Set.indicator (annulus d ε) f)

noncomputable def pvLimit (d : ℕ) (f : (Fin d → ℝ) → ℂ) (L : ℂ) : Prop :=
  Filter.Tendsto
    (fun ε : ℝ => restrictedIntegral d ε f)
    (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
    (nhds L)

noncomputable def claim_1 : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q →
    (∀ X : Fin p → ℝ,
      pvLimit p
        (fun t : Fin p → ℝ =>
          (1 - Complex.exp (Complex.I * (scalarProduct p t X : ℂ))) /
            ((euclidNorm p t : ℝ) : ℂ) ^ (p + 1))
        ((c p * euclidNorm p X : ℝ) : ℂ)) ∧
    (∀ Y : Fin q → ℝ,
      pvLimit q
        (fun s : Fin q → ℝ =>
          (1 - Complex.exp (Complex.I * (scalarProduct q s Y : ℂ))) /
            ((euclidNorm q s : ℝ) : ℂ) ^ (q + 1))
        ((c q * euclidNorm q Y : ℝ) : ℂ))

end Audit.A10234s21
