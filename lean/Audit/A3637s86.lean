import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s86

open Matrix

/-- A norm on a field K, as in the paper: a map γ : K → [0,∞) with
(1) γ x = 0 ↔ x = 0, (2) γ (x*y) = γ x * γ y, (3) γ (x+y) ≤ γ x + γ y. -/
def IsNormOnField {K : Type} [Field K] (γ : K → ℝ) : Prop :=
  (∀ x, 0 ≤ γ x) ∧
  (∀ x, γ x = 0 ↔ x = 0) ∧
  (∀ x y, γ (x * y) = γ x * γ y) ∧
  (∀ x y, γ (x + y) ≤ γ x + γ y)

/-- A discrete norm: a norm satisfying the ultra-metric inequality, and whose
range on the units of K is a discrete subgroup of the multiplicative group (0,∞). -/
def IsDiscreteNorm {K : Type} [Field K] (γ : K → ℝ) : Prop :=
  IsNormOnField γ ∧
  (∀ x y, γ (x + y) ≤ max (γ x) (γ y)) ∧
  DiscreteTopology ↥(Set.range fun x : Kˣ => γ (x : K))

/-- π is a uniformizer for the discrete norm γ, i.e. it generates the
maximal ideal m = {x | γ x < 1} of the ring of integers {x | γ x ≤ 1}. -/
def IsUniformizer {K : Type} [Field K] (γ : K → ℝ) (π : K) : Prop :=
  ∀ x, γ x < 1 ↔ ∃ y, γ y ≤ 1 ∧ x = π * y

/-- The set D of diagonal matrices with powers of the uniformizer on the diagonal. -/
def Dset {K : Type} [Field K] {n : ℕ} (π : K) :
    Set ((Matrix (Fin n) (Fin n) K)ˣ) :=
  {g | ∃ k : Fin n → ℤ, ∀ i j, (g : Matrix (Fin n) (Fin n) K) i j =
    if i = j then π ^ (k i) else 0}

/-- The set U of unipotent upper triangular matrices. -/
def Uset {K : Type} [Field K] {n : ℕ} :
    Set ((Matrix (Fin n) (Fin n) K)ˣ) :=
  {g | (∀ i, (g : Matrix (Fin n) (Fin n) K) i i = 1) ∧
       (∀ i j, j < i → (g : Matrix (Fin n) (Fin n) K) i j = 0)}

/-- The set DU. -/
def Tset {K : Type} [Field K] {n : ℕ} (π : K) :
    Set ((Matrix (Fin n) (Fin n) K)ˣ) :=
  {g | ∃ d ∈ Dset π, ∃ u ∈ Uset, g = d * u}

/-- The set of invertible upper triangular matrices. -/
def UpperTriSet {K : Type} [Field K] {n : ℕ} :
    Set ((Matrix (Fin n) (Fin n) K)ˣ) :=
  {g | ∀ i j, j < i → (g : Matrix (Fin n) (Fin n) K) i j = 0}

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ) (γ : K → ℝ) (π : K),
    IsDiscreteNorm γ →
    IsUniformizer γ π →
    ∃ (D : Subgroup (Matrix (Fin n) (Fin n) K)ˣ)
      (U : Subgroup (Matrix (Fin n) (Fin n) K)ˣ)
      (T : Subgroup (Matrix (Fin n) (Fin n) K)ˣ),
      (↑D : Set (Matrix (Fin n) (Fin n) K)ˣ) = Dset π ∧
      (↑U : Set (Matrix (Fin n) (Fin n) K)ˣ) = Uset ∧
      (∀ d ∈ D, ∀ u ∈ U, d * u * d⁻¹ ∈ U) ∧
      (↑T : Set (Matrix (Fin n) (Fin n) K)ˣ) = Tset π ∧
      (↑T : Set (Matrix (Fin n) (Fin n) K)ˣ) = UpperTriSet

end Audit.A3637s86
