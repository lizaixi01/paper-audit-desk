import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5082s10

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

/-- Proposition 6.2. Least-squares residuals are exactly the divergence-free flows. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (w R : Flow n), (∀ i j, w i j = w j i) →
    (∀ i j, 0 ≤ w i j) → edgeFlow w R → solenoidal w R →
    ∃ v : ℝ,
      IsLeast {a : ℝ | ∃ Z, curlImage w Z ∧ edges w (fun i j => |Z i j - R i j|) = a} v ∧
      IsGreatest {a : ℝ | ∃ X, closedFlow w X ∧
        (∀ i j, 0 < w i j → |X i j| ≤ (w i j)⁻¹) ∧ pairing w X R = a} v

end Audit.A5082s10
