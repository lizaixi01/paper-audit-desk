import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10732s1

open MeasureTheory

abbrev Obs (d : ℕ) := (Fin d → ℝ) × ℝ
abbrev Sample (n d : ℕ) := Fin (n+1) → Obs d
abbrev Score (d : ℕ) := Obs d → Multiset (Obs d) → ℝ

variable {n d : ℕ}

noncomputable def lawQ (P : Measure (Obs d)) (w : (Fin d → ℝ) → ℝ) :
    Measure (Obs d) :=
  P.withDensity (fun z => ENNReal.ofReal (w z.1))

noncomputable def sampleLaw (n : ℕ) (P Q : Measure (Obs d)) : Measure (Sample n d) :=
  Measure.pi (fun i : Fin (n+1) => if i = Fin.last n then Q else P)

def conformity (S : Score d) (z : Sample n d) (i : Fin (n+1)) : ℝ :=
  S (z i) (((Finset.univ.erase i).val).map z)

def bandEvent (n : ℕ) (w : (Fin d → ℝ) → ℝ) (S : Score d) (α : ℝ) :
    Set (Sample n d) :=
  {z | let W := ∑ i, w (z i).1
       0 < W ∧
       (∑ i : Fin n, if conformity S z i.castSucc < conformity S z (Fin.last n)
         then w (z i.castSucc).1 / W else 0) < 1 - α}

def claim_1 : Prop :=
  ∀ (n d : ℕ) (P : Measure (Obs d)) [IsProbabilityMeasure P]
      (w : (Fin d → ℝ) → ℝ), Measurable w → (∀ x, 0 ≤ w x) →
    IsProbabilityMeasure (lawQ P w) →
    ∀ (S : Score d) (α : ℝ), 0 < α → α < 1 →
      let μ := sampleLaw n P (lawQ P w)
      NullMeasurableSet (bandEvent n w S α) μ →
      1 - α ≤ μ.real (bandEvent n w S α)

end Audit.A10732s1
