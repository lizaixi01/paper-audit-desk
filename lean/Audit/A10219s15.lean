import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s15

open scoped BigOperators
open scoped Classical

noncomputable def vecNormSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * x i

noncomputable def matVecMul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    Fin m → ℝ :=
  fun i => ∑ j : Fin n, A i j * x j

noncomputable def matrixSpectralNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup {t : ℝ | ∃ x : Fin n → ℝ,
    vecNormSq x ≤ 1 ∧ t = Real.sqrt (vecNormSq (matVecMul A x))}

noncomputable def rowNormSq {n r : ℕ} (u : Fin r → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k : Fin r, u k i * u k i

noncomputable def maxRowNormSq {n r : ℕ} (u : Fin r → Fin n → ℝ) : ℝ :=
  sSup {t : ℝ | ∃ i : Fin n, t = rowNormSq u i}

noncomputable def coherence {n r : ℕ} (u : Fin r → Fin n → ℝ) : ℝ :=
  ((n : ℝ) / (r : ℝ)) * maxRowNormSq u

def IsOrthonormalFamily {n r : ℕ} (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ k l : Fin r,
    (∑ i : Fin n, u k i * u l i) = (if k = l then (1 : ℝ) else 0)

noncomputable def projMatrix {n r : ℕ} (u : Fin r → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ k : Fin r, u k i * u k j

noncomputable def idMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then (1 : ℝ) else 0

noncomputable def svdMatrix {n1 n2 r : ℕ}
    (σ : Fin r → ℝ) (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => ∑ k : Fin r, σ k * u k i * v k j

noncomputable def EMatrix {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => ∑ k : Fin r, u k i * v k j

def IsRankRSVD {n1 n2 r : ℕ}
    (M : Matrix (Fin n1) (Fin n2) ℝ) (σ : Fin r → ℝ)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ) : Prop :=
  (∀ k : Fin r, 0 < σ k) ∧
  IsOrthonormalFamily u ∧
  IsOrthonormalFamily v ∧
  M = svdMatrix σ u v

noncomputable def projT {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  let PU : Matrix (Fin n1) (Fin n1) ℝ := projMatrix u
  let PV : Matrix (Fin n2) (Fin n2) ℝ := projMatrix v
  (PU * X + X * PV) - (PU * X * PV)

noncomputable def projTperp {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  let I1 : Matrix (Fin n1) (Fin n1) ℝ := idMatrix n1
  let I2 : Matrix (Fin n2) (Fin n2) ℝ := idMatrix n2
  ((I1 - projMatrix u) * X) * (I2 - projMatrix v)

noncomputable def projOmega {n1 n2 : ℕ}
    (δ : (Fin n1 × Fin n2) → Bool)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => if δ (i, j) then X i j else 0

noncomputable def bernoulliWeight {n1 n2 : ℕ} (p : ℝ)
    (δ : (Fin n1 × Fin n2) → Bool) : ℝ :=
  ∏ a : Fin n1 × Fin n2, (if δ a then p else 1 - p)

noncomputable def bernoulliProb {n1 n2 : ℕ} (p : ℝ)
    (event : ((Fin n1 × Fin n2) → Bool) → Prop) : ℝ :=
  ∑ δ : (Fin n1 × Fin n2) → Bool,
    (if event δ then bernoulliWeight p δ else 0)

noncomputable def sampleProb (n1 n2 m : ℕ) : ℝ :=
  (m : ℝ) / ((n1 : ℝ) * (n2 : ℝ))

noncomputable def HOperator {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (p : ℝ) (δ : (Fin n1 × Fin n2) → Bool)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j =>
    (projT u v X) i j -
      p⁻¹ * ((projT u v (projOmega δ (projT u v X))) i j)

noncomputable def iterateOp {n1 n2 : ℕ}
    (T : Matrix (Fin n1) (Fin n2) ℝ → Matrix (Fin n1) (Fin n2) ℝ)
    (k : ℕ) (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  Nat.rec X (fun _ Y => T Y) k

noncomputable def tailSeries {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (p : ℝ) (δ : (Fin n1 × Fin n2) → Bool) (k0 : ℕ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j =>
    tsum (fun q : ℕ =>
      (iterateOp (HOperator u v p δ) (k0 + q) (EMatrix u v)) i j)

noncomputable def highOrderLHS {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (p : ℝ) (δ : (Fin n1 × Fin n2) → Bool) (k0 : ℕ) : ℝ :=
  p⁻¹ * matrixSpectralNorm
    (projTperp u v (projOmega δ (projT u v (tailSeries u v p δ k0))))

noncomputable def ambientReal (n1 n2 : ℕ) : ℝ :=
  ((max n1 n2 : ℕ) : ℝ)

noncomputable def highOrderRHS (n1 n2 r m k0 : ℕ) (β μ0 Ck : ℝ) : ℝ :=
  Ck *
    Real.sqrt (((ambientReal n1 n2) ^ (2 : ℕ) * (r : ℝ)) / (m : ℝ)) *
    Real.rpow
      (((μ0 * ambientReal n1 n2 * (r : ℝ) * β *
        Real.log (ambientReal n1 n2)) / (m : ℝ)))
      ((k0 : ℝ) / 2)

noncomputable def highOrderThreshold (n1 n2 r : ℕ) (β μ0 C_R : ℝ) : ℝ :=
  (2 * C_R) ^ (2 : ℕ) * μ0 * ambientReal n1 n2 * (r : ℝ) * β *
    Real.log (ambientReal n1 n2)

def claim_1 : Prop :=
  ∃ C_R : ℝ, 0 < C_R ∧
  ∀ k0 : ℕ, 0 < k0 →
  ∃ C_k0 : ℝ, 0 < C_k0 ∧
  ∀ (n1 n2 r m : ℕ) (β μ0 : ℝ)
    (σ : Fin r → ℝ)
    (u : Fin r → Fin n1 → ℝ)
    (v : Fin r → Fin n2 → ℝ)
    (M : Matrix (Fin n1) (Fin n2) ℝ),
    0 < n1 → 0 < n2 → 0 < r → r ≤ n1 → r ≤ n2 →
    0 < m → m ≤ n1 * n2 → 0 < μ0 → 1 < β →
    IsRankRSVD M σ u v →
    max (coherence u) (coherence v) ≤ μ0 →
    (m : ℝ) ≥ highOrderThreshold n1 n2 r β μ0 C_R →
    bernoulliProb (sampleProb n1 n2 m)
      (fun δ : (Fin n1 × Fin n2) → Bool =>
        highOrderLHS u v (sampleProb n1 n2 m) δ k0 ≤
          highOrderRHS n1 n2 r m k0 β μ0 C_k0)
    ≥ 1 - Real.rpow (ambientReal n1 n2) (-β)

end Audit.A10219s15
