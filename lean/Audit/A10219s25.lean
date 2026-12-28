import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s25

open scoped Classical

noncomputable def rowNormSq {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin k, (X i j) ^ 2

noncomputable def cSq {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  sSup (Set.range (fun i : Fin m => rowNormSq X i))

noncomputable def cNorm {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  Real.sqrt (cSq X)

noncomputable def nu {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sInf {y : ℝ |
    ∃ (k : ℕ) (X : Matrix (Fin m) (Fin k) ℝ) (Y : Matrix (Fin n) (Fin k) ℝ),
      X * Matrix.transpose Y = B ∧ y = cNorm X * cNorm Y}

noncomputable def maxDiag {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (Set.range (fun i : Fin n => P i i))

noncomputable def coherence (n r : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (n : ℝ) / (r : ℝ) * maxDiag P

noncomputable def orthProj {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  U * Matrix.transpose U

noncomputable def eMatrix {n r : ℕ}
    (U V : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  U * Matrix.transpose V

noncomputable def projT {n r : ℕ}
    (U V : Matrix (Fin n) (Fin r) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let PU : Matrix (Fin n) (Fin n) ℝ := orthProj U
  let PV : Matrix (Fin n) (Fin n) ℝ := orthProj V
  (PU * X + X * PV) - (PU * X) * PV

noncomputable def mask {n : ℕ} (δ : Fin n × Fin n → Bool)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => if δ (i, j) = true then X i j else 0)

noncomputable def hOp {n r : ℕ} (δ : Fin n × Fin n → Bool) (p : ℝ)
    (U V : Matrix (Fin n) (Fin r) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  projT U V X - (p⁻¹) • projT U V (mask δ (projT U V X))

noncomputable def hCube {n r : ℕ} (δ : Fin n × Fin n → Bool) (p : ℝ)
    (U V : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let E : Matrix (Fin n) (Fin n) ℝ := eMatrix U V
  hOp δ p U V (hOp δ p U V (hOp δ p U V E))

noncomputable def bernoulliParameter (n m : ℕ) : ℝ :=
  (m : ℝ) / (n : ℝ) ^ 2

noncomputable def bernoulliWeight {n : ℕ} (p : ℝ)
    (δ : Fin n × Fin n → Bool) : ℝ :=
  ∏ x : Fin n × Fin n, if δ x = true then p else (1 - p)

noncomputable def bernoulliProb {n : ℕ} (p : ℝ)
    (event : (Fin n × Fin n → Bool) → Prop) : ℝ :=
  ∑ δ : (Fin n × Fin n → Bool),
    bernoulliWeight p δ * if event δ then (1 : ℝ) else 0

def claim_1 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ β : ℝ, 2 < β →
    ∃ K : ℝ, 0 < K ∧
    ∀ (n r : ℕ), 1 ≤ n → 1 ≤ r → r ≤ n →
    ∀ (m : ℕ), 0 < m → m ≤ n ^ 2 →
    ∀ (U V : Matrix (Fin n) (Fin r) ℝ),
      Matrix.transpose U * U = 1 →
      Matrix.transpose V * V = 1 →
    ∀ μ0 μ1 : ℝ, 0 < μ0 → 1 ≤ μ1 →
      max (coherence n r (orthProj U))
          (coherence n r (orthProj V)) ≤ μ0 →
      (∀ i j : Fin n,
        |((eMatrix U V) i j)| ≤
          μ1 * Real.sqrt ((r : ℝ) / (n : ℝ) ^ 2)) →
      (m : ℝ) ≥
          c * Real.rpow μ0 ((4 : ℝ) / 3) * (n : ℝ) *
            Real.rpow (r : ℝ) ((5 : ℝ) / 3) *
            (β * Real.log (n : ℝ)) →
      bernoulliProb (bernoulliParameter n m)
          (fun δ =>
            nu (hCube δ (bernoulliParameter n m) U V) ≤
              C * μ0 * (r : ℝ) / (n : ℝ)) ≥
        1 - K * Real.rpow (n : ℝ) (-β)

end Audit.A10219s25
