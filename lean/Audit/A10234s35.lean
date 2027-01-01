import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s35

abbrev EuclidVec (p : ℕ) := Fin p → ℝ

noncomputable def eNorm (p : ℕ) (x : EuclidVec p) : ℝ :=
  Real.sqrt (∑ i : Fin p, (x i) ^ 2)

noncomputable def eDist (p : ℕ) (x y : EuclidVec p) : ℝ :=
  eNorm p (fun i => x i - y i)

noncomputable def rowMean (p n : ℕ) (Xs : Fin n → EuclidVec p) (k : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ l : Fin n, eDist p (Xs k) (Xs l)

noncomputable def colMean (p n : ℕ) (Xs : Fin n → EuclidVec p) (l : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, eDist p (Xs k) (Xs l)

noncomputable def grandMean (p n : ℕ) (Xs : Fin n → EuclidVec p) : ℝ :=
  (1 / (n : ℝ) ^ 2) *
    ∑ k : Fin n, ∑ l : Fin n, eDist p (Xs k) (Xs l)

noncomputable def centeredEntry (p n : ℕ) (Xs : Fin n → EuclidVec p)
    (k l : Fin n) : ℝ :=
  eDist p (Xs k) (Xs l) - rowMean p n Xs k -
    colMean p n Xs l + grandMean p n Xs

noncomputable def VnSq (p q n : ℕ) (Xs : Fin n → EuclidVec p)
    (Ys : Fin n → EuclidVec q) : ℝ :=
  (1 / (n : ℝ) ^ 2) *
    ∑ k : Fin n, ∑ l : Fin n,
      centeredEntry p n Xs k l * centeredEntry q n Ys k l

noncomputable def rawKernel (p q : ℕ)
    (z1 z2 z3 z4 : EuclidVec p × EuclidVec q) : ℝ :=
  eDist p z1.1 z2.1 * eDist q z1.2 z2.2 +
    eDist p z1.1 z2.1 * eDist q z3.2 z4.2 -
    2 * (eDist p z1.1 z2.1 * eDist q z1.2 z3.2)

noncomputable def symKernel (p q : ℕ)
    (v : Fin 4 → EuclidVec p × EuclidVec q) : ℝ :=
  (∑ σ : Equiv.Perm (Fin 4),
    rawKernel p q
      (v (σ (0 : Fin 4))) (v (σ (1 : Fin 4)))
      (v (σ (2 : Fin 4))) (v (σ (3 : Fin 4)))) / (24 : ℝ)

def claim_1 : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q →
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (X : Ω → EuclidVec p) (Y : Ω → EuclidVec q),
    Measurable X → Measurable Y →
    MeasureTheory.Integrable (fun x => eNorm p x) (P.map X) →
    MeasureTheory.Integrable (fun y => eNorm q y) (P.map Y) →
    MeasureTheory.Integrable (fun x => (eNorm p x) ^ 2) (P.map X) →
    MeasureTheory.Integrable (fun y => (eNorm q y) ^ 2) (P.map Y) →
    P.map (fun ω => (X ω, Y ω)) = (P.map X).prod (P.map Y) →
    let π : MeasureTheory.Measure (EuclidVec p × EuclidVec q) :=
      (P.map X).prod (P.map Y)
    (∀ z : EuclidVec p × EuclidVec q,
      (∫ z1 : EuclidVec p × EuclidVec q,
        (∫ z2 : EuclidVec p × EuclidVec q,
          (∫ z3 : EuclidVec p × EuclidVec q,
            symKernel p q ![z, z1, z2, z3] ∂π) ∂π) ∂π) = 0) ∧
    (∀ (n : ℕ), 0 < n →
      ∀ (Xs : Fin n → EuclidVec p) (Ys : Fin n → EuclidVec q),
        (1 / (n : ℝ) ^ 4) *
          ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            rawKernel p q (Xs i, Ys i) (Xs j, Ys j)
              (Xs k, Ys k) (Xs l, Ys l) =
        VnSq p q n Xs Ys)

end Audit.A10234s35
