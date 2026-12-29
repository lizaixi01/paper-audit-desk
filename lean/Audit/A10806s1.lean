import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10806s1

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal Classical

abbrev Coord (p : ℕ) := Fin p → ℝ
abbrev Mat (n p : ℕ) := Matrix (Fin n) (Fin p) ℝ
abbrev PairIx (p : ℕ) := Fin p ⊕ Fin p
abbrev Aug (n p : ℕ) := Matrix (Fin n) (PairIx p) ℝ
variable {n p : ℕ}

def fixedPair (X K : Mat n p) : Prop :=
  let G := Xᵀ * X
  IsUnit G ∧ (∀ j, G j j = 1) ∧
  ∃ (s : Coord p) (U : Mat n p) (C : Mat p p),
    let D := Matrix.diagonal s
    (∀ j, 0 ≤ s j) ∧ (G + G - D).PosSemidef ∧ Uᵀ * U = 1 ∧ Uᵀ * X = 0 ∧
    Cᵀ * C = D + D - D * G⁻¹ * D ∧ K = X * (1 - G⁻¹ * D) + U * C ∧
    Kᵀ * K = G ∧ Xᵀ * K = G - D

def sideBySide (X K : Mat n p) : Aug n p :=
  Matrix.of (fun i => Sum.elim (X i) (K i))

def switch (A : Aug n p) (S : Finset (Fin p)) : Aug n p :=
  Matrix.of (fun i => Sum.elim
    (fun j => A i (if j ∈ S then .inr j else .inl j))
    (fun j => A i (if j ∈ S then .inl j else .inr j)))

def allowed (W : Aug n p → Coord n → Coord p) : Prop :=
  (∃ f : Matrix (PairIx p) (PairIx p) ℝ → (PairIx p → ℝ) → Coord p,
     ∀ A y, W A y = f (Aᵀ * A) (Aᵀ *ᵥ y)) ∧
  (∀ A y (S : Finset (Fin p)) j,
    W (switch A S) y j = W A y j * (if j ∈ S then -1 else 1))

def candidates (w : Coord p) (q : ℝ) : Set ℝ :=
  {t | (∃ j, t = |w j|) ∧ t ≠ 0 ∧
    (1 + ((Finset.univ.filter fun j => w j ≤ -t).card : ℝ)) /
      max ((Finset.univ.filter fun j => t ≤ w j).card : ℝ) 1 ≤ q}

noncomputable def discoveries (w : Coord p) (q : ℝ) : Finset (Fin p) :=
  Finset.univ.filter (fun j => ∃ t, IsLeast (candidates w q) t ∧ t ≤ w j)

noncomputable def falseFraction (b w : Coord p) (q : ℝ) : ℝ :=
  let S := discoveries w q
  ((S.filter (fun j => b j = 0)).card : ℝ) / max (S.card : ℝ) 1

def claim_1 : Prop :=
  ∀ (n p : ℕ), p < n → 2 * p ≤ n →
    ∀ (X K : Mat n p), fixedPair X K →
    ∀ (W : Aug n p → Coord n → Coord p), allowed W →
    ∀ (b : Coord p) (σ : ℝ≥0) (q : ℝ), 0 ≤ q → q ≤ 1 →
    let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 (σ^2))
    let loss := fun z : Coord n =>
      falseFraction b (W (sideBySide X K) (X *ᵥ b + z)) q
    Integrable loss μ → (∫ z, loss z ∂μ) ≤ q

end Audit.A10806s1
