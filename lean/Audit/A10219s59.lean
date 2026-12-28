import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s59

open scoped BigOperators

def vecDot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

def outer {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => x i * y j

def frob {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

def OrthonormalFamily {n r : ℕ} (a : Fin r → Fin n → ℝ) : Prop :=
  ∀ k l : Fin r, vecDot (a k) (a l) = if k = l then (1 : ℝ) else 0

def familySpan {n r : ℕ} (a : Fin r → Fin n → ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range a)

def IsOrthTo {n : ℕ} (S : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) : Prop :=
  ∀ y ∈ S, vecDot x y = 0

def spaceT {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ) :
    Submodule ℝ (Matrix (Fin n1) (Fin n2) ℝ) :=
  Submodule.span ℝ
    { A | (∃ k : Fin r, ∃ x : Fin n2 → ℝ, A = outer (u k) x) ∨
          (∃ k : Fin r, ∃ y : Fin n1 → ℝ, A = outer y (v k)) }

def spaceTperp {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ) :
    Submodule ℝ (Matrix (Fin n1) (Fin n2) ℝ) :=
  Submodule.span ℝ
    { A | ∃ x : Fin n1 → ℝ, ∃ y : Fin n2 → ℝ,
        IsOrthTo (familySpan u) x ∧
        IsOrthTo (familySpan v) y ∧
        A = outer x y }

def IsOrthProjectionMatrix {n : ℕ} (U : Submodule ℝ (Fin n → ℝ))
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P * P = P ∧
  Matrix.transpose P = P ∧
  (∀ x ∈ U, Matrix.mulVec P x = x) ∧
  (∀ x : Fin n → ℝ, Matrix.mulVec P x ∈ U)

def IsOrthProjectionOperator {m n : ℕ}
    (S : Submodule ℝ (Matrix (Fin m) (Fin n) ℝ))
    (P : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ X ∈ S, P X = X) ∧
  (∀ X, P X ∈ S) ∧
  (∀ X, ∀ Y ∈ S, frob (X - P X) Y = 0)

def IsReducedSVD {n1 n2 r : ℕ}
    (X0 : Matrix (Fin n1) (Fin n2) ℝ)
    (σ : Fin r → ℝ)
    (u : Fin r → Fin n1 → ℝ)
    (v : Fin r → Fin n2 → ℝ) : Prop :=
  OrthonormalFamily u ∧
  OrthonormalFamily v ∧
  (∀ k : Fin r, 0 < σ k) ∧
  X0 = ∑ k : Fin r, σ k • outer (u k) (v k)

def projectionFormula {n1 n2 : ℕ}
    (PU : Matrix (Fin n1) (Fin n1) ℝ)
    (PV : Matrix (Fin n2) (Fin n2) ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  PU * X + X * PV - PU * X * PV

def complementFormula {n1 n2 : ℕ}
    (PU : Matrix (Fin n1) (Fin n1) ℝ)
    (PV : Matrix (Fin n2) (Fin n2) ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  ((1 : Matrix (Fin n1) (Fin n1) ℝ) - PU) * X *
    ((1 : Matrix (Fin n2) (Fin n2) ℝ) - PV)

def claim_1 : Prop :=
  ∀ (n1 n2 r : ℕ)
    (X0 : Matrix (Fin n1) (Fin n2) ℝ)
    (σ : Fin r → ℝ)
    (u : Fin r → Fin n1 → ℝ)
    (v : Fin r → Fin n2 → ℝ),
    IsReducedSVD X0 σ u v →
    ∀ (PU : Matrix (Fin n1) (Fin n1) ℝ)
      (PV : Matrix (Fin n2) (Fin n2) ℝ)
      (PT : Matrix (Fin n1) (Fin n2) ℝ →ₗ[ℝ]
        Matrix (Fin n1) (Fin n2) ℝ)
      (PTc : Matrix (Fin n1) (Fin n2) ℝ →ₗ[ℝ]
        Matrix (Fin n1) (Fin n2) ℝ),
      IsOrthProjectionMatrix (familySpan u) PU →
      IsOrthProjectionMatrix (familySpan v) PV →
      IsOrthProjectionOperator (spaceT u v) PT →
      IsOrthProjectionOperator (spaceTperp u v) PTc →
      ∀ X : Matrix (Fin n1) (Fin n2) ℝ,
        PT X = projectionFormula PU PV X ∧
        PTc X =
          ((LinearMap.id :
            Matrix (Fin n1) (Fin n2) ℝ →ₗ[ℝ]
              Matrix (Fin n1) (Fin n2) ℝ) - PT) X ∧
        PTc X = complementFormula PU PV X

end Audit.A10219s59
