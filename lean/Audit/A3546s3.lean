import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s3

open MeasureTheory
open scoped BigOperators ENNReal

abbrev Row (n : ℕ) := Fin n → ℝ
abbrev Pattern (n : ℕ) := (k : Fin n) → Fin (k.val + 1) → ℝ

def rowValue {n : ℕ} (y : Row n) (j : ℕ) : ℝ :=
  if h : j < n then y ⟨j,h⟩ else 1

def patternValue {n : ℕ} (z : Pattern n) (k j : ℕ) : ℝ :=
  if h : k < n then rowValue (z ⟨k,h⟩) j else 1

def appendBottom {n : ℕ} (z : Pattern n) (y : Row (n+1)) : Pattern (n+1) :=
  fun k => Fin.lastCases (motive := fun i => Fin (i.val+1) → ℝ) y z k

noncomputable def updateRow {n : ℕ} (z : Pattern n) (weights : Row n) : ℕ → ℕ → ℝ
  | 0, _ => rowValue weights 0 * patternValue z 0 0
  | k+1, j =>
    let old := patternValue z
    let previous := updateRow z weights k
    if j = 0 then rowValue weights (k+1) * (old (k+1) 0 + previous 0)
    else if j = k+1 then
      old (k+1) j * old (k+1) (j-1) * previous (j-1) /
        ((old (k+1) (j-1) + previous (j-1)) * old k (j-1))
    else
      (old (k+1) (j-1) * previous (j-1) / old k (j-1)) *
        ((old (k+1) j + previous j) / (old (k+1) (j-1) + previous (j-1)))

noncomputable def positiveVolume : Measure ℝ :=
  volume.restrict (Set.Ioi (0 : ℝ))

noncomputable def rowVolume (n : ℕ) : Measure (Row n) :=
  Measure.pi (fun _ : Fin n => positiveVolume)

noncomputable def patternVolume (n : ℕ) : Measure (Pattern n) :=
  Measure.pi (fun k : Fin n => rowVolume (k.val+1))

noncomputable def gammaFactor (shape ratio : ℝ) : ℝ :=
  (Real.Gamma shape)⁻¹ * Real.rpow ratio shape * Real.exp (-ratio)

set_option maxHeartbeats 100000 in
noncomputable def bottomOperator {n : ℕ} (shape : Row (n+1))
    (y : Row (n+1)) (g : Row (n+1) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal
    ((∏ i : Fin n, Real.exp (-(u i.succ / y i.castSucc))) *
      ∏ j : Fin (n+1), gammaFactor (shape j) (y j / u j) / u j) * g u
    ∂(rowVolume (n+1))

set_option maxHeartbeats 100000 in
noncomputable def patternOperator {n : ℕ} (shape : Row (n+1))
    (z : Pattern (n+1)) (g : Pattern (n+1) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal
      (∏ j : Fin (n+1), gammaFactor (shape j) (1 / w j) / w j) *
      g (fun i j => updateRow z w i.val j.val) ∂(rowVolume (n+1))

set_option maxHeartbeats 100000 in
noncomputable def intertwiner {n : ℕ} (θ : Row (n+1))
    (y : Row (n+1)) (g : Pattern (n+1) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ l, (
    let z := appendBottom l y
    ENNReal.ofReal
      (∏ k : Fin n, ∏ j : Fin (k.val+1),
        let a := patternValue z k.val j.val
        let b := patternValue z (k.val+1) j.val
        let c := patternValue z (k.val+1) (j.val+1)
        Real.rpow (a/b) (rowValue θ (k.val+1) - rowValue θ j.val) *
          Real.exp (-(a/b) - c/a) / a) * g z)
    ∂(patternVolume n)

noncomputable def normalizer {n : ℕ} (θ : Row (n+1)) (y : Row (n+1)) : ℝ≥0∞ :=
  intertwiner θ y (fun _ => 1)

noncomputable def normalizedIntertwiner {n : ℕ} (θ : Row (n+1))
    (y : Row (n+1)) (g : Pattern (n+1) → ℝ≥0∞) : ℝ≥0∞ :=
  intertwiner θ y g / normalizer θ y

noncomputable def transformedBottom {n : ℕ} (θ shape : Row (n+1))
    (y : Row (n+1)) (g : Row (n+1) → ℝ≥0∞) : ℝ≥0∞ :=
  bottomOperator shape y (fun u => (normalizer θ u / normalizer θ y) * g u)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (n : ℕ) (α : ℕ → ℝ) (θ : Row (n+1)),
    (∀ t : ℕ, 1 ≤ t → ∀ j : Fin (n+1), 0 < α t + θ j) →
    ∀ (t : ℕ), 1 ≤ t → ∀ y : Row (n+1), (∀ j, 0 < y j) →
    ∀ g : Pattern (n+1) → ℝ≥0∞, Measurable g → (∃ b : ℝ≥0∞, b ≠ ⊤ ∧ ∀ z, g z ≤ b) →
      let shape := fun j => α t + θ j
      transformedBottom θ shape y (fun u => normalizedIntertwiner θ u g) =
        normalizedIntertwiner θ y (fun z => patternOperator shape z g)

end Audit.A3546s3
