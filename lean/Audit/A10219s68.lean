import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s68

noncomputable def vecInner {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

noncomputable def stdBasis (n : ℕ) (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then (1 : ℝ) else 0

noncomputable def matMul {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin m) (Fin p) ℝ :=
  fun i j => ∑ k : Fin n, A i k * B k j

noncomputable def matVec {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => ∑ j : Fin n, A i j * x j

noncomputable def outer {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => x i * y j

noncomputable def matInner {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

noncomputable def orthonormal {n r : ℕ} (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ k l : Fin r, vecInner (u k) (u l) = if k = l then (1 : ℝ) else 0

noncomputable def projMat {n r : ℕ} (u : Fin r → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ k : Fin r, u k i * u k j

noncomputable def projVec {n r : ℕ} (u : Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  matVec (projMat u) x

noncomputable def tangentProjection {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j =>
    matMul (projMat u) X i j +
    matMul X (projMat v) i j -
    matMul (matMul (projMat u) X) (projMat v) i j

noncomputable def tangentCoeff {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (a : Fin n1) (b : Fin n2) (a' : Fin n1) (b' : Fin n2) : ℝ :=
  matInner
    (tangentProjection u v (outer (stdBasis n1 a') (stdBasis n2 b')))
    (outer (stdBasis n1 a) (stdBasis n2 b))

noncomputable def tangentCoeffFormula {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (a : Fin n1) (b : Fin n2) (a' : Fin n1) (b' : Fin n2) : ℝ :=
  vecInner (stdBasis n1 a) (projVec u (stdBasis n1 a')) *
      (if b = b' then (1 : ℝ) else 0) +
    vecInner (stdBasis n2 b) (projVec v (stdBasis n2 b')) *
      (if a = a' then (1 : ℝ) else 0) -
    vecInner (stdBasis n1 a) (projVec u (stdBasis n1 a')) *
      vecInner (stdBasis n2 b) (projVec v (stdBasis n2 b'))

noncomputable def coherenceLe {n r : ℕ}
    (u : Fin r → Fin n → ℝ) (mu0 : ℝ) : Prop :=
  ∀ i : Fin n,
    ((n : ℝ) / (r : ℝ)) *
      vecInner (projVec u (stdBasis n i)) (projVec u (stdBasis n i)) ≤ mu0

def claim_1 : Prop :=
  ∀ (n1 n2 r : ℕ), 0 < n1 → 0 < n2 → 0 < r →
  ∀ (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ),
    orthonormal u → orthonormal v →
    (∀ (a : Fin n1) (b : Fin n2) (a' : Fin n1) (b' : Fin n2),
      tangentCoeff u v a b a' b' = tangentCoeffFormula u v a b a' b') ∧
    (∀ (mu0 : ℝ), 0 < mu0 → coherenceLe u mu0 → coherenceLe v mu0 →
      ∀ (a : Fin n1) (b : Fin n2) (a' : Fin n1) (b' : Fin n2),
        |tangentCoeff u v a b a' b'| ≤
          (2 * mu0 * (r : ℝ)) / ((min n1 n2 : ℕ) : ℝ))

end Audit.A10219s68
