import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5082s6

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

noncomputable def helm {n : ℕ} (w X : Flow n) : Flow n :=
  fun i j => if 0 < w i j then divergence w X i - divergence w X j +
    (∑ k, if 0 < w j k ∧ 0 < w k i then X i j + X j k + X k i else 0) / w i j else 0

def harmonic {n : ℕ} (w X : Flow n) := edgeFlow w X ∧ helm w X = 0

/-- Minimum norm preimage, i.e. A† A applied to Y, expressed by its fiber. -/
def minFiber {n : ℕ} (w Y P : Flow n) (kerA : Flow n → Prop) : Prop :=
  edgeFlow w P ∧ kerA (Y - P) ∧
  ∀ Z, edgeFlow w Z → kerA (Y - Z) → pairing w P P ≤ pairing w Z Z

def claim_1 : Prop :=
  ∀ (n : ℕ) (w Y : Flow n), weights w → edgeFlow w Y →
    ∀ s : Fin n → ℝ,
    (∀ t : Fin n → ℝ, pairing w (Y - gradient w s) (Y - gradient w s) ≤
      pairing w (Y - gradient w t) (Y - gradient w t)) →
    let R := Y - gradient w s
    solenoidal w R ∧ ∃ C H : Flow n, R = C + H ∧ pairing w C H = 0 ∧
      curlImage w C ∧ (∀ Z, curlImage w Z → pairing w (Y - C) Z = 0) ∧
      harmonic w H ∧ (∀ Z, harmonic w Z → pairing w (Y - H) Z = 0) ∧
      minFiber w Y C (closedFlow w) ∧ minFiber w Y (Y - H) (harmonic w)

end Audit.A5082s6
