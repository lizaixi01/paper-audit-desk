import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s22

open scoped BigOperators
open scoped Classical

noncomputable def basisMatrix {n : ℕ} (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if i = a then (1 : ℝ) else 0) * (if j = b then (1 : ℝ) else 0)

noncomputable def matrixInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

noncomputable def orthonormalFamily {n r : ℕ} (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ k l : Fin r, (∑ i : Fin n, u k i * u l i) = if k = l then 1 else 0

noncomputable def coherence {n r : ℕ} (u : Fin r → Fin n → ℝ) : ℝ :=
  (n : ℝ) / (r : ℝ) *
    sSup (Set.range (fun i : Fin n => ∑ k : Fin r, (u k i) ^ 2))

noncomputable def projectionMatrix {n r : ℕ} (u : Fin r → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ k : Fin r, u k i * u k j

noncomputable def projT {n r : ℕ}
    (u : Fin r → Fin n → ℝ) (v : Fin r → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let PU := projectionMatrix u
  let PV := projectionMatrix v
  PU * A + A * PV - PU * A * PV

noncomputable def spectralNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup { t : ℝ | ∃ x : Fin n → ℝ,
    (∑ i : Fin n, (x i) ^ 2) ≤ 1 ∧
    t = Real.sqrt (∑ i : Fin n, (∑ j : Fin n, A i j * x j) ^ 2) }

noncomputable def maxEntryNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup { t : ℝ | ∃ i j : Fin n, t = |A i j| }

noncomputable def bernoulliIndicator {n : ℕ}
    (δ : Fin n → Fin n → Bool) (a b : Fin n) : ℝ :=
  if δ a b then 1 else 0

noncomputable def xi {n : ℕ}
    (δ : Fin n → Fin n → Bool) (p : ℝ) (a b : Fin n) : ℝ :=
  bernoulliIndicator δ a b - p

noncomputable def bernoulliWeight {n : ℕ}
    (p : ℝ) (δ : Fin n → Fin n → Bool) : ℝ :=
  ∏ a : Fin n, ∏ b : Fin n, if δ a b then p else 1 - p

noncomputable def perturbMatrix {n r : ℕ}
    (u : Fin r → Fin n → ℝ) (v : Fin r → Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (p : ℝ)
    (δ : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ ω : Fin n × Fin n, ∑ ω' : Fin n × Fin n,
    if ω = ω' then 0 else
      ((xi δ p ω.1 ω.2 * xi δ p ω'.1 ω'.2 * X ω.1 ω.2 *
        matrixInner (projT u v (basisMatrix ω'.1 ω'.2))
          (basisMatrix ω.1 ω.2)) • basisMatrix ω.1 ω.2)

noncomputable def probability {n : ℕ} (p : ℝ)
    (E : (Fin n → Fin n → Bool) → Prop) : ℝ :=
  ∑ δ : (Fin n → Fin n → Bool),
    if E δ then bernoulliWeight p δ else 0

noncomputable def sampleProbability (n m : ℕ) : ℝ :=
  (m : ℝ) / (n : ℝ) ^ 2

noncomputable def claim_1 : Prop :=
  ∃ C0 : ℝ, 0 < C0 ∧
  ∀ β : ℝ, 2 < β →
  ∃ Ctail : ℝ, 0 < Ctail ∧
  ∀ (n r : ℕ), 1 ≤ r → r ≤ n →
  ∀ (u : Fin r → Fin n → ℝ) (v : Fin r → Fin n → ℝ),
    orthonormalFamily u → orthonormalFamily v →
  ∀ μ0 : ℝ, 0 < μ0 →
    coherence u ≤ μ0 → coherence v ≤ μ0 →
  ∀ X : Matrix (Fin n) (Fin n) ℝ,
  ∀ m : ℕ, 0 < m → m ≤ n ^ 2 →
    let p : ℝ := sampleProbability n m
    ((n : ℝ) * p ≥ 3 * μ0 * (r : ℝ) * β * Real.log (n : ℝ)) →
      probability p (fun δ : Fin n → Fin n → Bool =>
        (1 / (p ^ 2)) * spectralNorm (perturbMatrix u v X p δ) ≤
          C0 * ((Real.sqrt (μ0 * (r : ℝ)) * β * Real.log (n : ℝ)) / p) *
            maxEntryNorm X) ≥
        1 - Ctail * Real.rpow (n : ℝ) (-β)

end Audit.A10219s22
