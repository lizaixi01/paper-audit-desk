import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3460s5

noncomputable def policyMin {P : Type*} (f : P → ℝ) : ℝ :=
  sInf (Set.range f)

noncomputable def avgDistExpectation {S P : Type*} [MeasurableSpace S]
    (T : ℕ) (dt : P → ℕ → MeasureTheory.Measure S) (π : P) (f : S → ℝ) : ℝ :=
  (1 / (T : ℝ)) *
    ∑ t ∈ Finset.Icc 1 T, MeasureTheory.integral (dt π t) f

noncomputable def avgStateMass {S P : Type*} [MeasurableSpace S]
    (T : ℕ) (dt : P → ℕ → MeasureTheory.Measure S) (π : P) (s : S) : ℝ :=
  (1 / (T : ℝ)) *
    ∑ t ∈ Finset.Icc 1 T, ENNReal.toReal ((dt π t) {s})

noncomputable def mixPolicy {P : Type*} [AddCommGroup P] [Module ℝ P]
    (β : ℕ → ℝ) (πstar : P) (hatπ : ℕ → P) (i : ℕ) : P :=
  (β i) • πstar + (1 - β i) • (hatπ i)

noncomputable def empiricalExp {S P Ω : Type*} [MeasurableSpace S]
    (T m : ℕ) (loss : S → P → ℝ)
    (traj : P → ℕ → Fin m → Ω → Fin T → S)
    (πmix : ℕ → P) (i : ℕ) (ω : Ω) (π : P) : ℝ :=
  (1 / ((m : ℝ) * (T : ℝ))) *
    ∑ j : Fin m, ∑ t : Fin T,
      loss (traj (πmix i) i j ω t) π

noncomputable def avgEmpiricalLoss {S P Ω : Type*} [MeasurableSpace S]
    (N T m : ℕ) (loss : S → P → ℝ)
    (traj : P → ℕ → Fin m → Ω → Fin T → S)
    (πmix : ℕ → P) (seq : ℕ → P) (ω : Ω) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i ∈ Finset.Icc 1 N, empiricalExp T m loss traj πmix i ω (seq i)

noncomputable def hatEpsilon {S P Ω : Type*} [MeasurableSpace S]
    (N T m : ℕ) (loss : S → P → ℝ)
    (traj : P → ℕ → Fin m → Ω → Fin T → S)
    (πmix : ℕ → P) (ω : Ω) : ℝ :=
  policyMin (fun π : P =>
    (1 / (N : ℝ)) *
      ∑ i ∈ Finset.Icc 1 N, empiricalExp T m loss traj πmix i ω π)

noncomputable def gammaRegret {S P Ω : Type*} [MeasurableSpace S]
    (N T m : ℕ) (loss : S → P → ℝ)
    (traj : P → ℕ → Fin m → Ω → Fin T → S)
    (πmix : ℕ → P) (hatπ : ℕ → P) (ω : Ω) : ℝ :=
  avgEmpiricalLoss N T m loss traj πmix hatπ ω
    - hatEpsilon N T m loss traj πmix ω

noncomputable def trueLoss {S P : Type*} [MeasurableSpace S]
    (T : ℕ) (dt : P → ℕ → MeasureTheory.Measure S)
    (loss : S → P → ℝ) (π : P) : ℝ :=
  avgDistExpectation T dt π (fun s => loss s π)

noncomputable def nBeta (N T : ℕ) (β : ℕ → ℝ) : ℕ :=
  (Finset.Icc 1 N).sup (fun n =>
    @ite ℕ (β n > (1 : ℝ) / (T : ℝ))
      (Classical.propDecidable (β n > (1 : ℝ) / (T : ℝ))) n 0)

def claim_1 : Prop :=
  ∀ {S P Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω]
    [AddCommGroup P] [Module ℝ P]
    (Pmeas : MeasureTheory.Measure Ω)
    (hP : MeasureTheory.IsProbabilityMeasure Pmeas)
    (πstar : P) (dt : P → ℕ → MeasureTheory.Measure S)
    (loss : S → P → ℝ) (T N m : ℕ) (δ ellMax : ℝ)
    (β : ℕ → ℝ) (hatπ : ℕ → P)
    (traj : P → ℕ → Fin m → Ω → Fin T → S),
    1 ≤ T →
    1 ≤ N →
    1 ≤ m →
    0 < δ →
    δ < 1 →
    (∀ (π : P) (t : ℕ), 1 ≤ t → t ≤ T →
      MeasureTheory.IsProbabilityMeasure (dt π t)) →
    (∀ i, 1 ≤ i → 0 ≤ β i ∧ β i ≤ 1) →
    (∀ i j, 1 ≤ i → i ≤ j → β j ≤ β i) →
    (∀ i s, 1 ≤ i → i ≤ N →
      0 < avgStateMass T dt (hatπ i) s → loss s (hatπ i) ≤ ellMax) →
    (∀ (i : ℕ) (j : Fin m) (t : Fin T), 1 ≤ i → i ≤ N →
      MeasureTheory.Measure.map
        (fun ω => traj (mixPolicy β πstar hatπ i) i j ω t) Pmeas
        = dt (mixPolicy β πstar hatπ i) (t.val + 1)) →
    1 - δ ≤ ENNReal.toReal (Pmeas {ω : Ω |
      ∃ j, j ∈ Finset.Icc 1 N ∧
        trueLoss T dt loss (hatπ j) ≤
          hatEpsilon N T m loss traj (mixPolicy β πstar hatπ) ω
          + gammaRegret N T m loss traj (mixPolicy β πstar hatπ) hatπ ω
          + (2 * ellMax / (N : ℝ)) *
              ((nBeta N T β : ℝ) + (T : ℝ) *
                ∑ i ∈ Finset.Icc (nBeta N T β + 1) N, β i)
          + ellMax * Real.sqrt
              ((2 * Real.log (1 / δ)) / ((m : ℝ) * (N : ℝ)))})

end Audit.A3460s5
