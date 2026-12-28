import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s26

open scoped Classical BigOperators

def orthonormalSet {n r : ℕ} (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ k l : Fin r,
    (∑ i : Fin n, u k i * u l i) = if k = l then (1 : ℝ) else 0

noncomputable def projSpan {n r : ℕ} (u : Fin r → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ k : Fin r, u k i * u k j

noncomputable def sumOuter {n r : ℕ} (u v : Fin r → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ k : Fin r, u k i * v k j

noncomputable def maxRowSq {n r : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup'
    ⟨⟨0, hn⟩, Finset.mem_univ (⟨0, hn⟩ : Fin n)⟩
    (fun i : Fin n => ∑ j : Fin r, (A i j) ^ 2)

noncomputable def cNorm {n r : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  Real.sqrt (maxRowSq hn A)

noncomputable def coherence {n r : ℕ} (hn : 0 < n)
    (w : Fin r → Fin n → ℝ) : ℝ :=
  ((n : ℝ) / (r : ℝ)) * maxRowSq hn (fun i k => w k i)

noncomputable def projT {n r : ℕ} (u v : Fin r → Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let Pu := projSpan u
  let Pv := projSpan v
  Pu * X + X * Pv - (Pu * X) * Pv

noncomputable def mask {n : ℕ} (δ : Fin n × Fin n → Bool)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if δ (i, j) = true then X i j else 0

noncomputable def opH {n r : ℕ} (u v : Fin r → Fin n → ℝ) (p : ℝ)
    (δ : Fin n × Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let ptX := projT u v X
  ptX - (1 / p) • projT u v (mask δ ptX)

noncomputable def h3E {n r : ℕ} (u v : Fin r → Fin n → ℝ) (p : ℝ)
    (δ : Fin n × Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  let E := sumOuter u v
  opH u v p δ (opH u v p δ (opH u v p δ E))

noncomputable def alphaMatrix {n r : ℕ} (u v : Fin r → Fin n → ℝ) (p : ℝ)
    (δ : Fin n × Fin n → Bool) : Matrix (Fin n) (Fin r) ℝ :=
  let S := h3E u v p δ
  fun i j => ∑ b : Fin n, S i b * v j b

noncomputable def bernoulliWeight (n : ℕ) (p : ℝ)
    (δ : Fin n × Fin n → Bool) : ℝ :=
  p ^ ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun z : Fin n × Fin n => δ z = true)).card *
    (1 - p) ^ ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun z : Fin n × Fin n => δ z = false)).card

noncomputable def bernoulliProb (n : ℕ) (p : ℝ)
    (event : (Fin n × Fin n → Bool) → Prop) : ℝ :=
  ∑ δ : (Fin n × Fin n → Bool),
    if event δ then bernoulliWeight n p δ else 0

def claim_1 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ β : ℝ, 2 < β →
    ∃ K : ℝ, 0 < K ∧
      ∀ (n r m : ℕ) (μ0 : ℝ) (u v : Fin r → Fin n → ℝ)
        (hn : 0 < n) (hr : 0 < r) (hrn : r ≤ n)
        (hm0 : 0 < m) (hmn : m ≤ n * n) (hμ0 : 0 < μ0),
        orthonormalSet u →
        orthonormalSet v →
        max (coherence hn u) (coherence hn v) ≤ μ0 →
        c * Real.rpow μ0 ((4 : ℝ) / 3) * (n : ℝ) *
            Real.rpow (r : ℝ) ((5 : ℝ) / 3) *
            (β * Real.log (n : ℝ)) ≤ (m : ℝ) →
        bernoulliProb n ((m : ℝ) / ((n : ℝ) ^ 2))
          (fun δ : Fin n × Fin n → Bool =>
            cNorm hn (alphaMatrix u v ((m : ℝ) / ((n : ℝ) ^ 2)) δ) ≤
              C * Real.sqrt (μ0 * (r : ℝ) / (n : ℝ))) ≥
          1 - K * Real.rpow (n : ℝ) (-β)

end Audit.A10219s26
