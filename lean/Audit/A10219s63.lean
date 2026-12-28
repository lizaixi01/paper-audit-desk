import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s63

abbrev mcMat (m n : ℕ) := Fin m → Fin n → ℝ

def mcE (n : ℕ) (a : Fin n) : Fin n → ℝ :=
  fun i => if i = a then (1 : ℝ) else 0

def mcMatVec {m n : ℕ} (A : mcMat m n) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => ∑ j : Fin n, A i j * x j

def mcOuter {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) : mcMat m n :=
  fun i j => x i * y j

def mcVecNormSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

def mcFrobSq {m n : ℕ} (A : mcMat m n) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2

def mcMatInner {m n : ℕ} (A B : mcMat m n) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j * B i j

def mcTranspose {m n : ℕ} (A : mcMat m n) : mcMat n m :=
  fun i j => A j i

def mcMul {m n p : ℕ} (A : mcMat m n) (B : mcMat n p) : mcMat m p :=
  fun i k => ∑ j : Fin n, A i j * B j k

def mcAdd {m n : ℕ} (A B : mcMat m n) : mcMat m n :=
  fun i j => A i j + B i j

def mcSub {m n : ℕ} (A B : mcMat m n) : mcMat m n :=
  fun i j => A i j - B i j

def mcDiagSum {n : ℕ} (A : mcMat n n) : ℝ :=
  ∑ i : Fin n, A i i

def mcOrthProj {n : ℕ} (P : mcMat n n) : Prop :=
  mcTranspose P = P ∧ mcMul P P = P

def mcRankOne {m n : ℕ} (a : Fin m) (b : Fin n) : mcMat m n :=
  mcOuter (mcE m a) (mcE n b)

def mcProjVec {n : ℕ} (P : mcMat n n) (a : Fin n) : Fin n → ℝ :=
  mcMatVec P (mcE n a)

def mcProjT {n1 n2 : ℕ} (P : mcMat n1 n1) (Q : mcMat n2 n2)
    (X : mcMat n1 n2) : mcMat n1 n2 :=
  fun i j =>
    (mcMul P X) i j + (mcMul X Q) i j -
      (mcMul (mcMul P X) Q) i j

noncomputable def mcCoherence (n r : ℕ) (P : mcMat n n) : ℝ :=
  ((n : ℝ) / (r : ℝ)) *
    sSup {x : ℝ | ∃ a : Fin n, x = mcVecNormSq (mcProjVec P a)}

def mcCoordImage {n1 n2 : ℕ} (P : mcMat n1 n1) (Q : mcMat n2 n2)
    (a : Fin n1) (b : Fin n2) : mcMat n1 n2 :=
  mcProjT P Q (mcRankOne a b)

def claim_1 : Prop :=
  ∀ (n1 n2 r : ℕ),
    0 < n1 → 0 < n2 → 0 < r → r ≤ n1 → r ≤ n2 →
    ∀ (mu0 : ℝ), 0 < mu0 →
    ∀ (P : mcMat n1 n1) (Q : mcMat n2 n2),
      mcOrthProj P →
      mcOrthProj Q →
      mcDiagSum P = (r : ℝ) →
      mcDiagSum Q = (r : ℝ) →
      max (mcCoherence n1 r P) (mcCoherence n2 r Q) ≤ mu0 →
      ∀ (a : Fin n1) (b : Fin n2),
        mcCoordImage P Q a b =
          mcSub
            (mcAdd
              (mcOuter (mcProjVec P a) (mcE n2 b))
              (mcOuter (mcE n1 a) (mcProjVec Q b)))
            (mcOuter (mcProjVec P a) (mcProjVec Q b)) ∧
        mcFrobSq (mcCoordImage P Q a b) =
          mcMatInner (mcCoordImage P Q a b) (mcRankOne a b) ∧
        mcMatInner (mcCoordImage P Q a b) (mcRankOne a b) =
          mcVecNormSq (mcProjVec P a) +
          mcVecNormSq (mcProjVec Q b) -
          mcVecNormSq (mcProjVec P a) * mcVecNormSq (mcProjVec Q b) ∧
        mcFrobSq (mcCoordImage P Q a b) ≤
          (2 * mu0 * (r : ℝ)) / ((min n1 n2 : ℕ) : ℝ)

end Audit.A10219s63
