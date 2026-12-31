import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s22

open MeasureTheory

noncomputable def dotR {ι : Type*} [Fintype ι] (x y : ι → ℝ) : ℝ :=
  Finset.univ.sum (fun i : ι => x i * y i)

noncomputable def euclidNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  Real.sqrt (Finset.univ.sum (fun i : ι => (x i) ^ 2))

noncomputable def cConst (d : ℕ) : ℝ :=
  Real.rpow Real.pi (((1 : ℝ) + (d : ℝ)) / 2) /
    Real.Gamma (((1 : ℝ) + (d : ℝ)) / 2)

noncomputable def integrand (p q : ℕ)
    (X : Fin p → ℝ) (Y : Fin q → ℝ)
    (z : Sum (Fin p) (Fin q) → ℝ) : ℂ :=
  let t : Fin p → ℝ := fun i => z (Sum.inl i)
  let s : Fin q → ℝ := fun j => z (Sum.inr j)
  let a : ℝ := dotR t X + dotR s Y
  ((1 : ℂ) - Complex.exp (Complex.I * (a : ℂ))) /
    (((euclidNorm t) ^ (1 + p) * (euclidNorm s) ^ (1 + q) : ℝ) : ℂ)

noncomputable def shell (p q : ℕ) (ε : ℝ) :
    Set ((Sum (Fin p) (Fin q)) → ℝ) :=
  {z | ε ≤ euclidNorm z ∧ euclidNorm z ≤ (1 : ℝ) / ε}

noncomputable def truncatedIntegral (p q : ℕ)
    (X : Fin p → ℝ) (Y : Fin q → ℝ) (ε : ℝ) : ℂ :=
  ∫ z in shell p q ε, integrand p q X Y z

noncomputable def claim_1 : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q →
    ∀ (X : Fin p → ℝ) (Y : Fin q → ℝ),
      Filter.Tendsto (fun ε : ℝ => truncatedIntegral p q X Y ε)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (((cConst p * cConst q * euclidNorm X * euclidNorm Y : ℝ) : ℂ)))

end Audit.A10234s22
