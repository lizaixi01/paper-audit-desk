import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2606s9

def IsWeighingMatrix (n k : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j ∈ ({1, -1, 0} : Set ℤ)) ∧
  W * W.transpose = (k : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

def AreUnbiased (n k : ℕ) (W1 W2 : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  let M : Matrix (Fin n) (Fin n) ℝ := (1 / Real.sqrt (k : ℝ)) • (W1 * W2.transpose).map (Int.cast)
  (∀ i j, M i j ∈ ({1, -1, 0} : Set ℝ)) ∧
  M * M.transpose = (k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)

def ExistsSetMUWM (f n k : ℕ) : Prop :=
  ∃ S : Finset (Matrix (Fin n) (Fin n) ℤ),
    S.card = f ∧
    (∀ W ∈ S, IsWeighingMatrix n k W) ∧
    (∀ W1 ∈ S, ∀ W2 ∈ S, W1 ≠ W2 → AreUnbiased n k W1 W2)

def A (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) : Set ℝ :=
  {z | ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ z = inner ℝ x y}

def IsOrthonormalBasis (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ v : Fin n → EuclideanSpace ℝ (Fin n), Orthonormal ℝ v ∧ Set.range v = B

def ExistsSphericalSet (f n k : ℕ) : Prop :=
  ∃ X : Set (EuclideanSpace ℝ (Fin n)),
    X ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
    A n X = {1 / Real.sqrt (k : ℝ), -1 / Real.sqrt (k : ℝ), 0} ∧
    ∃ P : Fin (f + 1) → Set (EuclideanSpace ℝ (Fin n)),
      (∀ i, P i ⊆ X) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      (⋃ i, P i) = X ∧
      (∀ i, IsOrthonormalBasis n (P i))

def claim_1 : Prop :=
  ∀ (f n k : ℕ), 0 < f → 0 < n → 0 < k → 2 ≤ f →
    (ExistsSetMUWM f n k ↔ ExistsSphericalSet f n k)

end Audit.A2606s9
