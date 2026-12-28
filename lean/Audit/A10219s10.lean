import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s10

open scoped Classical
open scoped BigOperators

noncomputable def claimFrobNorm {n1 n2 : ℕ} (X : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n1, ∑ j : Fin n2, (X i j) ^ 2)

def claimOrthonormal {r n : ℕ} (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ k l : Fin r,
    (∑ i : Fin n, u k i * u l i) = (if k = l then (1 : ℝ) else 0)

def claimCoherenceAtMost {r n : ℕ} (u : Fin r → Fin n → ℝ) (μ0 : ℝ) : Prop :=
  ∀ i : Fin n, ((n : ℝ) / (r : ℝ)) * (∑ k : Fin r, (u k i) ^ 2) ≤ μ0

noncomputable def claimSubspaceProj {r n : ℕ} (u : Fin r → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ k : Fin r, u k i * u k j

noncomputable def claimProjT {r n1 n2 : ℕ}
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) : Matrix (Fin n1) (Fin n2) ℝ :=
  claimSubspaceProj u * X + X * claimSubspaceProj v -
    (claimSubspaceProj u * X) * claimSubspaceProj v

noncomputable def claimProjOmega {n1 n2 : ℕ}
    (δ : Fin n1 → Fin n2 → Bool) (X : Matrix (Fin n1) (Fin n2) ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => if δ i j then X i j else 0

noncomputable def claimSamplingProb (n1 n2 m : ℕ) : ℝ :=
  (m : ℝ) / ((n1 : ℝ) * (n2 : ℝ))

noncomputable def claimBernoulliWeight (n1 n2 : ℕ) (p : ℝ)
    (δ : Fin n1 → Fin n2 → Bool) : ℝ :=
  ∏ i : Fin n1, ∏ j : Fin n2, if δ i j then p else 1 - p

noncomputable def claimBernoulliProb (n1 n2 : ℕ) (p : ℝ)
    (E : (Fin n1 → Fin n2 → Bool) → Prop) : ℝ :=
  ∑ δ : (Fin n1 → Fin n2 → Bool),
    if E δ then claimBernoulliWeight n1 n2 p δ else 0

noncomputable def claimAmbientN (n1 n2 : ℕ) : ℕ :=
  max n1 n2

def claimRudelsonEvent (n1 n2 r m : ℕ) (μ0 C_R β : ℝ)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (δ : Fin n1 → Fin n2 → Bool) : Prop :=
  ∀ X : Matrix (Fin n1) (Fin n2) ℝ,
    claimFrobNorm
      (claimProjT u v (claimProjOmega δ (claimProjT u v X)) -
        ((claimSamplingProb n1 n2 m) • (claimProjT u v X))) ≤
      (claimSamplingProb n1 n2 m) * C_R *
        Real.sqrt
          (μ0 * (claimAmbientN n1 n2 : ℝ) * (r : ℝ) *
            (β * Real.log (claimAmbientN n1 n2 : ℝ)) / (m : ℝ)) *
        claimFrobNorm X

def claimCorollaryEvent (n1 n2 r m : ℕ)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (δ : Fin n1 → Fin n2 → Bool) : Prop :=
  ∀ X : Matrix (Fin n1) (Fin n2) ℝ,
    claimFrobNorm (claimProjOmega δ (claimProjT u v X)) ≤
      Real.sqrt (3 * claimSamplingProb n1 n2 m / 2) *
        claimFrobNorm (claimProjT u v X)

def claimIsRudelsonConstant (C_R : ℝ) : Prop :=
  ∀ (n1 n2 r m : ℕ) (μ0 β : ℝ)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ),
    0 < n1 → 0 < n2 → 0 < r → 0 < m → m ≤ n1 * n2 →
    0 < μ0 → claimOrthonormal u → claimOrthonormal v →
    claimCoherenceAtMost u μ0 → claimCoherenceAtMost v μ0 →
    1 < β →
    C_R * Real.sqrt
      (μ0 * (claimAmbientN n1 n2 : ℝ) * (r : ℝ) *
        (β * Real.log (claimAmbientN n1 n2 : ℝ)) / (m : ℝ)) < 1 →
    (1 : ℝ) - 3 * Real.rpow (claimAmbientN n1 n2 : ℝ) (-β) ≤
      claimBernoulliProb n1 n2 (claimSamplingProb n1 n2 m)
        (fun δ => claimRudelsonEvent n1 n2 r m μ0 C_R β u v δ)

def claim_1 : Prop :=
  ∃ C_R : ℝ, 0 < C_R ∧ claimIsRudelsonConstant C_R ∧
    ∀ (n1 n2 r m : ℕ) (μ0 β : ℝ)
      (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ),
      0 < n1 → 0 < n2 → 0 < r → 0 < m → m ≤ n1 * n2 →
      0 < μ0 → claimOrthonormal u → claimOrthonormal v →
      claimCoherenceAtMost u μ0 → claimCoherenceAtMost v μ0 →
      1 < β →
      C_R * Real.sqrt
        (μ0 * (claimAmbientN n1 n2 : ℝ) * (r : ℝ) *
          Real.log (claimAmbientN n1 n2 : ℝ) / (m : ℝ)) ≤ (1 : ℝ) / 2 →
      (1 : ℝ) - 3 * Real.rpow (claimAmbientN n1 n2 : ℝ) (-β) ≤
        claimBernoulliProb n1 n2 (claimSamplingProb n1 n2 m)
          (fun δ => claimCorollaryEvent n1 n2 r m u v δ)

end Audit.A10219s10
