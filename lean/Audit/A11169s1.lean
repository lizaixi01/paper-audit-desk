import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11169s1

open MeasureTheory ProbabilityTheory
open scoped Classical

variable {p : ℕ}

def flip34 (S : Finset (Fin p)) (w : Fin p → ℝ) (j : Fin p) :=
  if j ∈ S then -w j else w j

noncomputable def pos34 (w : Fin p → ℝ) (t : ℝ) :=
  Finset.univ.filter (fun j => t ≤ w j)

noncomputable def neg34 (w : Fin p → ℝ) (t : ℝ) :=
  Finset.univ.filter (fun j => w j ≤ -t)

def pass34 (w : Fin p → ℝ) (q d t : ℝ) :=
  0 < t ∧ (∃ i, |w i| = t) ∧
  0 < (pos34 w t).card ∧ d + ((neg34 w t).card : ℝ) ≤ q * (pos34 w t).card

noncomputable def select34 (w : Fin p → ℝ) (q d : ℝ) :=
  Finset.univ.filter fun j => ∃ t : ℝ, pass34 w q d t ∧ t ≤ w j

noncomputable def modified34 (w : Fin p → ℝ) (H : Finset (Fin p)) (q : ℝ) : ℝ :=
  let B := select34 w q 0
  if q = 0 then 0 else ((B ∩ H).card : ℝ) / (B.card + 1/q)

noncomputable def ordinary34 (w : Fin p → ℝ) (H : Finset (Fin p)) (q : ℝ) : ℝ :=
  let B := select34 w q 1
  ((B ∩ H).card : ℝ) / ((max B.card 1 : ℕ) : ℝ)

def claim_1 : Prop :=
  ∀ (p : ℕ) (H : Finset (Fin p)) (Ω R : Type*) [MeasurableSpace Ω] [MeasurableSpace R]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → R) (W : Ω → Fin p → ℝ),
    Measurable Y → Measurable W →
    (∀ A : Set R, MeasurableSet A → ∀ S : Finset (Fin p), S ⊆ H →
      IdentDistrib W (fun ω => flip34 S (W ω)) (P.restrict (Y ⁻¹' A)) (P.restrict (Y ⁻¹' A))) →
    ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∀ A : Set R, MeasurableSet A →
      (∫ ω in Y ⁻¹' A, modified34 (W ω) H q ∂P) ≤ q * P.real (Y ⁻¹' A) ∧
      (∫ ω in Y ⁻¹' A, ordinary34 (W ω) H q ∂P) ≤ q * P.real (Y ⁻¹' A)

end Audit.A11169s1
