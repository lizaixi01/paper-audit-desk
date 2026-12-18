import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6915

open scoped BigOperators Topology
open Filter

/- Corrected statement of Lemma 5 for arXiv math/0611932, with the paper's
   left-product convention prod_{i=1}^k A_i = A_k ... A_1. -/

def IsStochasticL {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j = 1

def IsSIAL {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  IsStochasticL A ∧ ∃ f : Fin r → ℝ, ∀ i j, Tendsto (fun k : ℕ => (A ^ k) i j) atTop (𝓝 (f j))

def IsScramblingL {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∀ i1 i2, 0 < ∑ j, min (A i1 j) (A i2 j)

noncomputable def numSIAL (r : ℕ) : ℕ :=
  Nat.card {p : Fin r → Fin r → Bool //
    ∃ A : Matrix (Fin r) (Fin r) ℝ, IsSIAL A ∧ ∀ i j, p i j = true ↔ 0 < A i j}

/-- The left product of the paper over the half-open index range [k1, k2):
A (k2 - 1) ... A k1. -/
def matProdL {r : ℕ} (A : ℕ → Matrix (Fin r) (Fin r) ℝ) (k1 k2 : ℕ) :
    Matrix (Fin r) (Fin r) ℝ :=
  ((List.range (k2 - k1)).map (fun i => A (k2 - 1 - i))).prod

/-- Lemma 5: a product of more than num(r) SIA matrices, all of whose
sub-products are SIA, is scrambling. -/
def claim_5 : Prop :=
  ∀ (r k : ℕ) (A : ℕ → Matrix (Fin r) (Fin r) ℝ),
    (∀ i, 1 ≤ i → i ≤ k → IsSIAL (A i)) →
    (∀ k1 k2, 1 ≤ k1 → k1 < k2 → k2 ≤ k → IsSIAL (matProdL A k1 (k2 + 1))) →
    numSIAL r < k →
    IsScramblingL (matProdL A 1 (k + 1))

end Audit.A6915
