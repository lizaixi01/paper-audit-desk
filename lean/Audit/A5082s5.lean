import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5082s5

abbrev Flow (n : ℕ) := Fin n → Fin n → ℝ

def skew {n : ℕ} (X : Flow n) : Prop := ∀ i j, X i j = -X j i

def edgeFlow {n : ℕ} (w X : Flow n) : Prop :=
  skew X ∧ ∀ i j, w i j = 0 → X i j = 0

noncomputable def edges {n : ℕ} (w g : Flow n) : ℝ :=
  ∑ i, ∑ j, if i < j ∧ 0 < w i j then g i j else 0

noncomputable def pairing {n : ℕ} (w X Y : Flow n) : ℝ :=
  edges w (fun i j => w i j * X i j * Y i j)

def solenoidal {n : ℕ} (w X : Flow n) : Prop :=
  ∀ i, ∑ j, w i j * X i j = 0

def closedFlow {n : ℕ} (w X : Flow n) : Prop :=
  edgeFlow w X ∧ ∀ i j k, 0 < w i j → 0 < w j k → 0 < w k i →
    X i j + X j k + X k i = 0

/-- In finite dimension im(curl*) is the orthogonal complement of ker(curl). -/
def curlImage {n : ℕ} (w Z : Flow n) : Prop :=
  edgeFlow w Z ∧ ∀ X, closedFlow w X → pairing w Z X = 0


def weights {n : ℕ} (w : Flow n) : Prop :=
  (∀ i j, w i j = w j i) ∧ (∀ i j, 0 ≤ w i j) ∧ ∀ i, w i i = 0

noncomputable def divergence {n : ℕ} (w X : Flow n) (i : Fin n) :=
  ∑ j, w i j * X i j

noncomputable def gradient {n : ℕ} (w : Flow n) (s : Fin n → ℝ) : Flow n :=
  fun i j => if 0 < w i j then s j - s i else 0


/-- The diagonal as displayed after (23), with the summation index renamed. -/
noncomputable def printedL {n : ℕ} (w : Flow n) (s : Fin n → ℝ) (i : Fin n) :=
  ∑ j, (if j = i then ∑ r, w r r else -w i j) * s j

noncomputable def scoreSquare {n : ℕ} (x : Fin n → ℝ) := ∑ i, (x i)^2

def claim_1 : Prop :=
  ∀ (n : ℕ) (w Y : Flow n), weights w → edgeFlow w Y →
    let err := fun s => pairing w (Y - gradient w s) (Y - gradient w s)
    let L := fun s => -divergence w (gradient w s)
    let b := -divergence w Y
    (∀ s, L s = printedL w s) ∧
    (∀ s, (∀ t, err s ≤ err t) → L s = b) ∧
    (∃ s, (∀ t, err s ≤ err t) ∧ (∀ t, (∀ u, err t ≤ err u) → scoreSquare s ≤ scoreSquare t) ∧
      (∀ t, scoreSquare (L s - b) ≤ scoreSquare (L t - b)) ∧
      ∀ t, (∀ u, scoreSquare (L t - b) ≤ scoreSquare (L u - b)) → scoreSquare s ≤ scoreSquare t)

end Audit.A5082s5
