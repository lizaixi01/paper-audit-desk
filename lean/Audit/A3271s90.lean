import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s90

noncomputable def prediction {m n : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (β : Fin m → ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ j, β j • X j

noncomputable def correlation {m n : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) (j : Fin m) : ℝ :=
  inner ℝ (X j) (y - μ)

noncomputable def maxCorrelation {m n : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup (Set.range fun j => |correlation X y μ j|)

noncomputable def maximalSet {m n : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) : Set (Fin m) :=
  {j | |correlation X y μ j| = maxCorrelation X y μ}

noncomputable def signColumn {m n : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  Real.sign (correlation X y μ j) • X j

noncomputable def gram {m n : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin m)) :
    Matrix (↑B) (↑B) ℝ :=
  fun i j => inner ℝ (signColumn X y μ i) (signColumn X y μ j)

noncomputable def aConstant {m n : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin m)) : ℝ :=
  (∑ i : ↑B, ∑ j : ↑B, (gram X y μ B)⁻¹ i j) ^ (-(1 / 2 : ℝ))

noncomputable def equiangular {m n : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i : ↑B,
    (aConstant X y μ B * ∑ j : ↑B, (gram X y μ B)⁻¹ i j) •
      signColumn X y μ i

noncomputable def stagewiseCone {m n : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ P : Fin m → ℝ, (∀ j, 0 ≤ P j) ∧
    (∀ j, j ∉ maximalSet X y μ → P j = 0) ∧
    v = ∑ j, P j • signColumn X y μ j}

def StagewiseDirection {m n : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (B : Finset (Fin m)) (P : Fin m → ℝ),
    (↑B : Set (Fin m)) ⊆ maximalSet X y μ ∧
    (∀ j, 0 ≤ P j) ∧
    (∀ j, j ∉ B → P j = 0) ∧
    (∀ j, j ∈ B → 0 < P j) ∧
    (∑ j, P j = 1) ∧
    v = ∑ j, P j • signColumn X y μ j ∧
    v = aConstant X y μ B • equiangular X y μ B ∧
    (∀ j ∈ maximalSet X y μ, j ∉ B →
      inner ℝ (signColumn X y μ j) v ≥ (aConstant X y μ B) ^ 2)

def StagewiseEstimate {m n : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (β : Fin m → ℝ) : Prop :=
  ∃ (b : ℝ → Fin m → ℝ) (z : ℝ) (v : EuclideanSpace ℝ (Fin n)),
    b z = β ∧
    HasDerivWithinAt (fun t => prediction X (b t)) v (Set.Ioi z) z ∧
    StagewiseDirection X y (prediction X β) v

noncomputable def forwardMaxCorrelation {m n : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y μ u : EuclideanSpace ℝ (Fin n)) (γ : ℝ) : ℝ :=
  maxCorrelation X y (μ + γ • u)

def claim_1 : Prop :=
  ∀ (m n : ℕ)
    (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (β : Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin n)),
    (∑ i, y i = 0) →
    (∀ j, ∑ i, X j i = 0) →
    (∀ j, ∑ i, (X j i) ^ 2 = 1) →
    LinearIndependent ℝ X →
    StagewiseEstimate X y β →
    (∀ j, 0 ≤ correlation X y (prediction X β) j) →
    ‖u‖ = 1 →
    u ∈ stagewiseCone X y (prediction X β) →
    HasDerivWithinAt (forwardMaxCorrelation X y (prediction X β) u)
      (-(sInf ((fun j => |inner ℝ (X j) u|) '' maximalSet X y (prediction X β))))
      (Set.Ioi 0) 0

end Audit.A3271s90
