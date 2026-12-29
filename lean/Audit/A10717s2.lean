import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10717s2

open MeasureTheory
variable {n : ℕ} {X T : Type}

abbrev Sample (n : ℕ) (X : Type) := Fin (n+1) → X × ℝ
abbrev Model (X T : Type) := (m : ℕ) → (Fin m → X × ℝ × T) → X → ℝ
abbrev Resid (n : ℕ) := Fin (n+1) → ℝ

noncomputable def wt (w : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  Fin.lastCases 1 w i / ((∑ j, w j) + 1)

def permZ (k : Fin (n+1)) (z : Sample n X) : Sample n X :=
  fun i => z (Equiv.swap k (Fin.last n) i)

noncomputable def errorsOn (z : Sample n X) (g : X → ℝ) : Resid n :=
  fun i => |(z i).2 - g (z i).1|

noncomputable def fit (A : Model X T) (t : Fin (n+1) → T) (z : Sample n X) : X → ℝ :=
  A (n+1) (fun i => ((z i).1, (z i).2, t i))

noncomputable def scores (A : Model X T) (t : Fin (n+1) → T) (z : Sample n X) : Resid n :=
  errorsOn z (fit A t z)

noncomputable def atTruth (A : Model X T) (t : Fin (n+1) → T)
    (k : Fin (n+1)) (z : Sample n X) : Resid n :=
  errorsOn z (fit A t (permZ k z))

def covered (w : Fin n → ℝ) (α : ℝ) (r : Resid n) : Prop :=
  (∑ i : Fin n, if r i.castSucc < r (Fin.last n) then wt w i.castSucc else 0) < 1 - α

variable [MeasurableSpace X]
noncomputable def mixProb (P : Measure (Sample n X)) (w : Fin n → ℝ)
    (E : Fin (n+1) → Sample n X → Prop) : ℝ :=
  ∑ k, wt w k * P.real {z | E k z}

noncomputable def tvDist (P : Measure (Sample n X)) (r s : Sample n X → Resid n) : ℝ :=
  sSup {d : ℝ | ∃ B : Set (Resid n), MeasurableSet B ∧
    d = |P.real (r ⁻¹' B) - P.real (s ⁻¹' B)|}

noncomputable def gap (P : Measure (Sample n X)) (w : Fin n → ℝ)
    (r : Sample n X → Resid n) : ℝ :=
  ∑ i : Fin n, wt w i.castSucc * tvDist P r (r ∘ permZ i.castSucc)

def regular (P : Measure (Sample n X)) (r : Sample n X → Resid n) : Prop :=
  ∀ k : Fin (n+1), AEMeasurable (r ∘ permZ k) P

def claim_1 : Prop :=
  ∀ (n : ℕ) (X : Type) [MeasurableSpace X] (P : Measure (Sample n X))
    [IsProbabilityMeasure P] (α : ℝ) (w : Fin n → ℝ),
    0 < α → α < 1 → (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) →
    (∀ (T : Type) (t : Fin (n+1) → T) (A : Model X T),
      (∀ m d, Measurable (A m d)) → regular P (scores A t) →
      mixProb P w (fun k z => Function.Injective (atTruth A t k z)) = 1 →
      mixProb P w (fun k z => covered w α (atTruth A t k z)) <
        1 - α + wt w (Fin.last n) + gap P w (scores A t)) ∧
    (∀ g : X → ℝ, Measurable g →
      P.real {z | Function.Injective (errorsOn z g)} = 1 →
      P.real {z | covered w α (errorsOn z g)} <
        1 - α + wt w (Fin.last n) + gap P w (fun z => errorsOn z g))

end Audit.A10717s2
