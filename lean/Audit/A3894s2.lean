import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3894s2

open Classical

def Grassmannian (m n : ℕ) : Type :=
  { P : Submodule ℝ (EuclideanSpace ℝ (Fin m)) // Module.finrank ℝ ↥P = n }

def dotProductE {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ k : Fin m, u k * v k

def IsPrincipalSystem (m n : ℕ) (P Q : Grassmannian m n)
    (u v : Fin n → EuclideanSpace ℝ (Fin m)) (θ : Fin n → ℝ) : Prop :=
  ∀ i : Fin n,
    0 ≤ θ i ∧ θ i ≤ Real.pi / 2 ∧
    u i ∈ P.1 ∧ v i ∈ Q.1 ∧
    dotProductE (u i) (u i) = 1 ∧ dotProductE (v i) (v i) = 1 ∧
    (∀ j : Fin n, j < i → dotProductE (u i) (u j) = 0 ∧ dotProductE (v i) (v j) = 0) ∧
    Real.cos (θ i) = dotProductE (u i) (v i) ∧
    ∀ u' ∈ P.1, ∀ v' ∈ Q.1,
      dotProductE u' u' = 1 → dotProductE v' v' = 1 →
      (∀ j : Fin n, j < i → dotProductE u' (u j) = 0 ∧ dotProductE v' (v j) = 0) →
      dotProductE u' v' ≤ dotProductE (u i) (v i)

noncomputable def chordalDist (m n : ℕ) (P Q : Grassmannian m n) : ℝ :=
  if h : ∃ p : (Fin n → EuclideanSpace ℝ (Fin m)) ×
               (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ),
             IsPrincipalSystem m n P Q p.1 p.2.1 p.2.2
  then Real.sqrt (∑ i : Fin n, (Real.sin ((Classical.choose h).2.2 i)) ^ 2)
  else 0

def IsOrthonormalGenMatrix (m n : ℕ) (P : Grassmannian m n)
    (A : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∃ b : Fin n → EuclideanSpace ℝ (Fin m),
    (∀ i j, A i j = b i j) ∧
    (∀ i, b i ∈ P.1) ∧
    Submodule.span ℝ (Set.range b) = P.1 ∧
    (∀ i k, dotProductE (b i) (b k) = if i = k then 1 else 0)

noncomputable def projMatrix (m n : ℕ) (P : Grassmannian m n) :
    Matrix (Fin m) (Fin m) ℝ :=
  if h : ∃ A, IsOrthonormalGenMatrix m n P A
  then Matrix.transpose (Classical.choose h) * Classical.choose h
  else 0

noncomputable def deTracedProjMatrix (m n : ℕ) (P : Grassmannian m n) :
    Matrix (Fin m) (Fin m) ℝ :=
  projMatrix m n P - ((n : ℝ) / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)

noncomputable def matL2Norm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin m, (M i j) ^ 2)

def claim_1 : Prop :=
  ∀ (m n : ℕ), 1 ≤ m → n ≤ m →
    let D := Nat.choose (m + 1) 2 - 1
    ∃ Φ : Matrix (Fin m) (Fin m) ℝ → EuclideanSpace ℝ (Fin D),
      (∀ M N, Matrix.transpose M = M → Matrix.trace M = 0 →
              Matrix.transpose N = N → Matrix.trace N = 0 →
              Φ (M + N) = Φ M + Φ N) ∧
      (∀ (c : ℝ) M, Matrix.transpose M = M → Matrix.trace M = 0 →
                    Φ (c • M) = c • Φ M) ∧
      (∀ y : EuclideanSpace ℝ (Fin D),
         ∃ M, Matrix.transpose M = M ∧ Matrix.trace M = 0 ∧ Φ M = y) ∧
      (∀ M N, Matrix.transpose M = M → Matrix.trace M = 0 →
              Matrix.transpose N = N → Matrix.trace N = 0 →
              Φ M = Φ N → M = N) ∧
      (∀ M, Matrix.transpose M = M → Matrix.trace M = 0 →
            ‖Φ M‖ = matL2Norm M) ∧
      (let emb : Grassmannian m n → EuclideanSpace ℝ (Fin D) :=
         fun P => Φ (deTracedProjMatrix m n P)
       Function.Injective emb ∧
       (∃ center : EuclideanSpace ℝ (Fin D), ∀ P : Grassmannian m n,
         dist (emb P) center =
           Real.sqrt ((n : ℝ) * ((m : ℝ) - (n : ℝ)) / (n : ℝ))) ∧
       (∀ P Q : Grassmannian m n,
         chordalDist m n P Q =
           (1 / Real.sqrt 2) * matL2Norm (projMatrix m n P - projMatrix m n Q)))

end Audit.A3894s2
