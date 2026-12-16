import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s7

noncomputable def cfp {k : ℕ} (ν : MeasureTheory.Measure ((Fin k → ℝ) × ℤ)) (h : (Fin k → ℝ) → ℝ) : ℝ :=
  (∫ z, (if z.2 = 0 then h z.1 else 0) ∂ν) / (ν {z | z.2 = 0}).toReal

noncomputable def cfn {k : ℕ} (ν : MeasureTheory.Measure ((Fin k → ℝ) × ℤ)) (h : (Fin k → ℝ) → ℝ) : ℝ :=
  (∫ z, (if z.2 = 1 then (1 - h z.1) else 0) ∂ν) / (ν {z | z.2 = 1}).toReal

noncomputable def baseRate {k : ℕ} (ν : MeasureTheory.Measure ((Fin k → ℝ) × ℤ)) : ℝ :=
  (ν {z | z.2 = 1}).toReal

noncomputable def condProb {k : ℕ} (ν : MeasureTheory.Measure ((Fin k → ℝ) × ℤ)) (h : (Fin k → ℝ) → ℝ) (p : ℝ) : ℝ :=
  (ν {z | h z.1 = p ∧ z.2 = 1}).toReal / (ν {z | h z.1 = p}).toReal

noncomputable def calibGap {k : ℕ} (ν : MeasureTheory.Measure ((Fin k → ℝ) × ℤ)) (h : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ p in Set.Icc (0 : ℝ) 1, |condProb ν h p - p| * (ν {z | h z.1 = p}).toReal

def isClassifier {k : ℕ} (h : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x, 0 ≤ h x ∧ h x ≤ 1

noncomputable def costG {k : ℕ} (ν : MeasureTheory.Measure ((Fin k → ℝ) × ℤ)) (a b : ℝ) (h : (Fin k → ℝ) → ℝ) : ℝ :=
  a * cfp ν h + b * cfn ν h

def claim_1 : Prop :=
  ∀ (k : ℕ) (t : Fin 2) (νs : Fin 2 → MeasureTheory.Measure ((Fin k → ℝ) × ℤ)),
    (∀ i, MeasureTheory.IsProbabilityMeasure (νs i)) →
    ∀ (a b δcal : ℝ) (h hprime : (Fin k → ℝ) → ℝ),
      isClassifier h →
      isClassifier hprime →
      0 ≤ a →
      0 ≤ b →
      (a ≠ 0 ∨ b ≠ 0) →
      calibGap (νs t) h = δcal →
      (cfp (νs t) hprime < cfp (νs t) h - 4 * δcal / (1 - baseRate (νs t)) ∨
        cfn (νs t) hprime < cfn (νs t) h - 4 * δcal / baseRate (νs t)) →
      (costG (νs t) a b hprime < costG (νs t) a b h ∨ calibGap (νs t) h > δcal)

end Audit.A3066s7
