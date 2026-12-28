import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s2

noncomputable def cConst (d : ℕ) : ℝ :=
  Real.pi ^ ((1 + (d : ℝ)) / 2) / Real.Gamma ((1 + (d : ℝ)) / 2)

noncomputable def distWeight (p q : ℕ)
    (t : EuclideanSpace ℝ (Fin p)) (s : EuclideanSpace ℝ (Fin q)) : ℝ :=
  (cConst p * cConst q * ‖t‖ ^ (p + 1) * ‖s‖ ^ (q + 1))⁻¹

noncomputable def sampleDistance {n d : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (k l : Fin n) : ℝ :=
  ‖u k - u l‖

noncomputable def rowMean {n d : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ l : Fin n, sampleDistance u k l

noncomputable def colMean {n d : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (l : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, sampleDistance u k l

noncomputable def grandMean {n d : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / ((n : ℝ) ^ 2)) *
    ∑ k : Fin n, ∑ l : Fin n, sampleDistance u k l

noncomputable def centeredDistance {n d : ℕ}
    (u : Fin n → EuclideanSpace ℝ (Fin d)) (k l : Fin n) : ℝ :=
  sampleDistance u k l - rowMean u k - colMean u l + grandMean u

noncomputable def empiricalDistanceCovarianceSq {n p q : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → EuclideanSpace ℝ (Fin q)) : ℝ :=
  (1 / ((n : ℝ) ^ 2)) *
    ∑ k : Fin n, ∑ l : Fin n,
      centeredDistance x k l * centeredDistance y k l

noncomputable def charExp {d : ℕ}
    (t x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * ((inner ℝ t x) : ℂ))

noncomputable def empiricalCharX {n p : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (t : EuclideanSpace ℝ (Fin p)) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k : Fin n, charExp t (x k)

noncomputable def empiricalCharY {n q : ℕ}
    (y : Fin n → EuclideanSpace ℝ (Fin q))
    (s : EuclideanSpace ℝ (Fin q)) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k : Fin n, charExp s (y k)

noncomputable def empiricalCharJoint {n p q : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → EuclideanSpace ℝ (Fin q))
    (t : EuclideanSpace ℝ (Fin p))
    (s : EuclideanSpace ℝ (Fin q)) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k : Fin n,
    Complex.exp
      (Complex.I * (((inner ℝ t (x k) + inner ℝ s (y k)) : ℝ) : ℂ))

noncomputable def empiricalCharDiff {n p q : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → EuclideanSpace ℝ (Fin q))
    (t : EuclideanSpace ℝ (Fin p))
    (s : EuclideanSpace ℝ (Fin q)) : ℂ :=
  empiricalCharJoint x y t s - empiricalCharX x t * empiricalCharY y s

noncomputable def weightedNormSq (p q : ℕ)
    (γ : EuclideanSpace ℝ (Fin p) →
         EuclideanSpace ℝ (Fin q) → ℂ) : ℝ :=
  ∫ t : EuclideanSpace ℝ (Fin p),
    (∫ s : EuclideanSpace ℝ (Fin q),
        ‖γ t s‖ ^ 2 * distWeight p q t s ∂MeasureTheory.volume)
    ∂MeasureTheory.volume

def claim_1 : Prop :=
  ∀ (p q n : ℕ), 0 < p → 0 < q → 0 < n →
    ∀ (x : Fin n → EuclideanSpace ℝ (Fin p))
      (y : Fin n → EuclideanSpace ℝ (Fin q)),
      empiricalDistanceCovarianceSq x y =
        weightedNormSq p q (fun t s => empiricalCharDiff x y t s)

end Audit.A10234s2
