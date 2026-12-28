import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s11

open scoped BigOperators Classical

noncomputable def vecDot {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

def orthonormalFamily {n r : ℕ} (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ k l : Fin r, vecDot (u k) (u l) = if k = l then (1 : ℝ) else 0

noncomputable def vectorProjectionMatrix {n r : ℕ}
    (u : Fin r → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ k : Fin r, u k i * u k j

noncomputable def unitOuterSum {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => ∑ k : Fin r, u k i * v k j

noncomputable def weightedOuterSum {n1 n2 r : ℕ}
    (sigma : Fin r → ℝ) (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => ∑ k : Fin r, sigma k * u k i * v k j

noncomputable def entryMaxAbs {n1 n2 : ℕ}
    (A : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  sSup {x : ℝ | ∃ i : Fin n1, ∃ j : Fin n2, x = |(A i j)|}

noncomputable def vecNormSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

noncomputable def matrixSpectralNorm {n1 n2 : ℕ}
    (A : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  sSup {t : ℝ |
    ∃ x : (Fin n2 → ℝ),
      vecNormSq x = 1 ∧
        t = Real.sqrt (∑ i : Fin n1, (∑ j : Fin n2, A i j * x j) ^ 2)}

noncomputable def trueCount {n1 n2 : ℕ}
    (delta : (Fin n1 × Fin n2) → Bool) : ℕ :=
  ∑ x : (Fin n1 × Fin n2), if delta x = true then 1 else 0

noncomputable def bernoulliMass {n1 n2 : ℕ} (p : ℝ)
    (delta : (Fin n1 × Fin n2) → Bool) : ℝ :=
  p ^ trueCount delta * (1 - p) ^ (n1 * n2 - trueCount delta)

noncomputable def bernoulliProbability {n1 n2 : ℕ} (p : ℝ)
    (event : ((Fin n1 × Fin n2) → Bool) → Prop) : ℝ :=
  ∑ delta : ((Fin n1 × Fin n2) → Bool),
    if event delta then bernoulliMass p delta else 0

noncomputable def maskMatrix {n1 n2 : ℕ}
    (delta : (Fin n1 × Fin n2) → Bool)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => if delta (i, j) = true then X i j else 0

noncomputable def projT {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  let PU : Matrix (Fin n1) (Fin n1) ℝ := vectorProjectionMatrix u
  let PV : Matrix (Fin n2) (Fin n2) ℝ := vectorProjectionMatrix v
  PU * X + X * PV - PU * X * PV

noncomputable def projTperp {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  X - projT u v X

def claim_1 : Prop :=
  ∀ (beta lam : ℝ), 2 ≤ beta → 1 ≤ lam →
    ∃ C0 : ℝ, 0 < C0 ∧
      ∀ (n1 n2 r : ℕ) (hn1 : 0 < n1) (hn2 : 0 < n2)
        (M : Matrix (Fin n1) (Fin n2) ℝ)
        (sigma : Fin r → ℝ)
        (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
        (mu1 : ℝ),
          1 ≤ mu1 →
          (∀ k : Fin r, 0 < sigma k) →
          orthonormalFamily u →
          orthonormalFamily v →
          M = weightedOuterSum sigma u v →
          entryMaxAbs (unitOuterSum u v) ≤
            mu1 * Real.sqrt ((r : ℝ) / ((n1 : ℝ) * (n2 : ℝ))) →
          ∀ (m : ℕ), 0 < m → m ≤ n1 * n2 →
            (m : ℝ) ≥
              lam * (mu1 ^ 2) * ((max n1 n2 : ℕ) : ℝ) * (r : ℝ) * beta *
                Real.log ((max n1 n2 : ℕ) : ℝ) →
            let p : ℝ := (m : ℝ) / ((n1 : ℝ) * (n2 : ℝ))
            let E0 : Matrix (Fin n1) (Fin n2) ℝ := unitOuterSum u v
            let event : ((Fin n1 × Fin n2) → Bool) → Prop :=
              fun delta =>
                (matrixSpectralNorm
                    (projTperp u v (maskMatrix delta (projT u v E0)))) / p ≤
                  C0 / Real.sqrt lam
            bernoulliProbability p event ≥
              1 - Real.rpow ((max n1 n2 : ℕ) : ℝ) (-beta)

end Audit.A10219s11
