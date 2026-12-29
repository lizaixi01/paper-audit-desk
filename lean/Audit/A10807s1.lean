import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10807s1

open MeasureTheory
open scoped BigOperators Classical

abbrev Vec (p : ℕ) := Fin p → ℝ
abbrev Design (n p : ℕ) := Fin n → Vec p
variable {n p : ℕ}

noncomputable def empiricalSq (e : Vec n) : ℝ :=
  (∑ i, (e i)^2) / (n : ℝ)

noncomputable def indexVal (X : Design n p) (u : Vec p) (i : Fin n) : ℝ :=
  ∑ j, X i j * u j

noncomputable def prediction (X : Design n p) (d : Vec p) : ℝ :=
  Real.sqrt (empiricalSq (indexVal X d))

noncomputable def euclid (d : Vec p) : ℝ := Real.sqrt (∑ j, (d j)^2)

noncomputable def active (b : Vec p) : Finset (Fin p) := Finset.univ.filter (fun j => b j ≠ 0)

noncomputable def oneOn (S : Finset (Fin p)) (d : Vec p) : ℝ := ∑ j ∈ S, |d j|

def restricted (X : Design n p) (b : Vec p) (c k t : ℝ) : Prop :=
  let T := active b
  let D := {d : Vec p | oneOn Tᶜ d ≤ ((c+1)/(c-1)) * oneOn T d ∧ d ≠ 0}
  IsLeast ((fun d => Real.sqrt (T.card : ℝ) * prediction X d / oneOn T d) '' D) k ∧
  IsLeast ((fun d => prediction X d / euclid d) '' D) t

def fit (X : Design n p) (b : Vec p) (σ pen : ℝ) (e : Vec n) (u : Vec p) : Prop :=
  let y := fun i => indexVal X b i + σ * e i
  let obj := fun v : Vec p =>
    Real.sqrt (empiricalSq (fun i => y i - indexVal X v i)) +
      (pen / (n : ℝ)) * oneOn Finset.univ v
  ∀ v, obj u ≤ obj v

def dominates (X : Design n p) (c pen : ℝ) (e : Vec n) : Prop :=
  0 < empiricalSq e ∧
    ∀ j : Fin p, c * ((n : ℝ) * |((∑ i, X i j * e i) / (n : ℝ)) /
      Real.sqrt (empiricalSq e)|) ≤ pen

def claim_1 : Prop :=
  ∀ (n p : ℕ), 0 < n → 0 < p →
    ∀ (X : Design n p) (b : Vec p) (σ : ℝ) (F : Measure ℝ) [IsProbabilityMeasure F],
    0 < σ → Integrable (fun z : ℝ => z) F → Integrable (fun z : ℝ => z^2) F →
    (∫ z, z ∂F) = 0 → (∫ z, z^2 ∂F) = 1 →
    (active b).card < n → (∀ j, empiricalSq (fun i => X i j) = 1) →
    ∀ (c pen ρ k t : ℝ), 1 < c → 0 ≤ pen → ρ < 1 → restricted X b c k t → 0 < k →
    let s := Real.sqrt ((active b).card : ℝ)
    let A := 2 * (1 + 1/c) / (k * (1-ρ^2))
    let μ := Measure.pi (fun _ : Fin n => F)
    let reg : Set (Vec n) := {e | dominates X c pen e}
    pen * s ≤ (n : ℝ) * k * ρ →
    (∀ (e : Vec n) (u : Vec p), fit X b σ pen e u → e ∈ reg →
      prediction X (u-b) ≤ A * σ * Real.sqrt (empiricalSq e) * (pen * s / (n : ℝ))) ∧
    (∀ (α γ ω : ℝ) (est : Vec n → Vec p), 0 < α → α < 1 → 0 ≤ γ → γ ≤ 1 → 0 ≤ ω →
      (∀ e, fit X b σ pen e (est e)) →
      let small := {e : Vec n | empiricalSq e ≤ ω^2}
      let success := {e : Vec n |
        t * euclid (est e-b) ≤ prediction X (est e-b) ∧
        prediction X (est e-b) ≤ A * σ * ω * (pen * s / (n : ℝ))}
      NullMeasurableSet success μ →
      1 - α ≤ μ.real reg → 1 - γ ≤ μ.real small → 1 - α - γ ≤ μ.real success)

end Audit.A10807s1
