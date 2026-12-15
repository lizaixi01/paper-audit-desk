import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s17

open MeasureTheory Set Filter Topology

def FullMeasure {n : ℕ} (G : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  volume Gᶜ = 0

def LocallyFixed {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) → Finset (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ U ∈ 𝓝 y, ∀ z ∈ U, A z = A y

def LocallyLinear {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ U ∈ 𝓝 y, ∃ M : Matrix (Fin n) (Fin n) ℝ,
    ∀ z ∈ U, g z = M.mulVec (fun i => z i)

def LARSData (n m : ℕ) :=
  (ℕ → EuclideanSpace ℝ (Fin n) → Finset (Fin m)) ×
  (ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))

def claim_1 : Prop :=
  ∀ (n m : ℕ) (D : LARSData n m),
    ∀ k : ℕ, 0 ≤ k → k ≤ m →
      ∃ G : ℕ → Set (EuclideanSpace ℝ (Fin n)),
        IsOpen (G k) ∧
        FullMeasure (G k) ∧
        (∀ y ∈ G k,
          LocallyFixed (D.1 k) y ∧
          LocallyFixed (D.1 (k + 1)) y ∧
          (D.1 (k + 1) y).card = (D.1 k y).card + 1 ∧
          LocallyLinear (D.2 k) y) ∧
        (∀ i j : ℕ, i ≤ j → j ≤ m → G j ⊆ G i)

end Audit.A3358s17
