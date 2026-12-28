import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s12

open scoped BigOperators
open scoped Classical

noncomputable def vecNormSq {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i) ^ 2

noncomputable def vecNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (vecNormSq x)

noncomputable def matVec {n1 n2 : ℕ}
    (A : Matrix (Fin n1) (Fin n2) ℝ) (x : Fin n2 → ℝ) : Fin n1 → ℝ :=
  fun i => ∑ j : Fin n2, A i j * x j

noncomputable def spectralNorm {n1 n2 : ℕ}
    (A : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  sSup {t : ℝ | ∃ x : Fin n2 → ℝ, vecNorm x = 1 ∧ t = vecNorm (matVec A x)}

noncomputable def outerProduct {n1 n2 : ℕ}
    (u : Fin n1 → ℝ) (v : Fin n2 → ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => u i * v j

noncomputable def sumOuter {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  ∑ k : Fin r, outerProduct (u k) (v k)

noncomputable def projMat {n r : ℕ} (w : Fin r → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ k : Fin r, outerProduct (w k) (w k)

noncomputable def idMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 1 else 0

noncomputable def projT {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  projMat u * X + X * projMat v - projMat u * X * projMat v

noncomputable def projTperp {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  (idMat n1 - projMat u) * X * (idMat n2 - projMat v)

noncomputable def sampleMatrix {n1 n2 : ℕ}
    (delta : (Fin n1 × Fin n2 → Bool))
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => if delta (i, j) then X i j else 0

noncomputable def HOp {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (delta : (Fin n1 × Fin n2 → Bool)) (p : ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  projT u v X - (p⁻¹) • projT u v (sampleMatrix delta (projT u v X))

noncomputable def finalMatrix {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (delta : (Fin n1 × Fin n2 → Bool)) (p : ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  let E := sumOuter u v
  let HE := HOp u v delta p E
  projTperp u v (sampleMatrix delta (projT u v HE))

noncomputable def orderOneLeft {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (delta : (Fin n1 × Fin n2 → Bool)) (p : ℝ) : ℝ :=
  p⁻¹ * spectralNorm (finalMatrix u v delta p)

noncomputable def coherenceAt {n r : ℕ}
    (w : Fin r → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k : Fin r, (w k i) ^ 2

noncomputable def samplingProb (n1 n2 m : ℕ) : ℝ :=
  (m : ℝ) / ((n1 : ℝ) * (n2 : ℝ))

noncomputable def bernoulliWeight {n1 n2 : ℕ} (p : ℝ)
    (delta : (Fin n1 × Fin n2 → Bool)) : ℝ :=
  ∏ a : (Fin n1 × Fin n2), if delta a then p else 1 - p

noncomputable def bernoulliProb {n1 n2 : ℕ} (p : ℝ)
    (event : (Fin n1 × Fin n2 → Bool) → Prop) : ℝ :=
  ∑ delta : (Fin n1 × Fin n2 → Bool),
    bernoulliWeight p delta * (if event delta then 1 else 0)

def claim_1 : Prop :=
  ∀ (beta lam : ℝ), 2 ≤ beta → 1 ≤ lam →
  ∃ (C1 c1 : ℝ), 0 < C1 ∧ 0 < c1 ∧
  ∀ (n1 n2 r m : ℕ)
    (mu0 mu1 : ℝ)
    (M : Matrix (Fin n1) (Fin n2) ℝ)
    (sigma : Fin r → ℝ)
    (u : Fin r → Fin n1 → ℝ)
    (v : Fin r → Fin n2 → ℝ),
    0 < n1 → 0 < n2 → 0 < r → r ≤ n1 → r ≤ n2 →
    0 < m → m ≤ n1 * n2 →
    0 < mu0 → 1 ≤ mu1 →
    (∀ k : Fin r, 0 < sigma k) →
    (∀ k l : Fin r,
      (∑ i : Fin n1, u k i * u l i) = if k = l then 1 else 0) →
    (∀ k l : Fin r,
      (∑ j : Fin n2, v k j * v l j) = if k = l then 1 else 0) →
    (∀ i : Fin n1, ∀ j : Fin n2,
      M i j = ∑ k : Fin r, sigma k * u k i * v k j) →
    (∀ i : Fin n1,
      ((n1 : ℝ) / (r : ℝ)) * coherenceAt u i ≤ mu0) →
    (∀ j : Fin n2,
      ((n2 : ℝ) / (r : ℝ)) * coherenceAt v j ≤ mu0) →
    (∀ i : Fin n1, ∀ j : Fin n2,
      |(sumOuter u v) i j| ≤
        mu1 * Real.sqrt ((r : ℝ) / ((n1 : ℝ) * (n2 : ℝ)))) →
    (lam * mu1 * max (Real.sqrt mu0) mu1 *
        ((max n1 n2 : ℕ) : ℝ) * (r : ℝ) * beta *
        Real.log ((max n1 n2 : ℕ) : ℝ) ≤ (m : ℝ) →
      bernoulliProb (samplingProb n1 n2 m)
        (fun (delta : (Fin n1 × Fin n2 → Bool)) =>
          orderOneLeft u v delta (samplingProb n1 n2 m) ≤ C1 * lam⁻¹) ≥
        1 - c1 * Real.rpow ((max n1 n2 : ℕ) : ℝ) (-beta))

end Audit.A10219s12
