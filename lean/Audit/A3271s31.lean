import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s31

noncomputable def curCorr {n m : ℕ} (x : Fin m → Fin n → ℝ) (y μ : Fin n → ℝ)
    (j : Fin m) : ℝ := ∑ i : Fin n, x j i * (y i - μ i)

noncomputable def gramA {n m : ℕ} (x : Fin m → Fin n → ℝ) (A : Finset (Fin m))
    (s : Fin m → ℝ) : Matrix A A ℝ :=
  fun i j => ∑ k : Fin n, (s i.1 * x i.1 k) * (s j.1 * x j.1 k)

noncomputable def onesInv {n m : ℕ} (x : Fin m → Fin n → ℝ) (A : Finset (Fin m))
    (s : Fin m → ℝ) : ℝ :=
  ∑ i : A, ∑ j : A, (gramA x A s)⁻¹ i j

noncomputable def angA {n m : ℕ} (x : Fin m → Fin n → ℝ) (A : Finset (Fin m))
    (s : Fin m → ℝ) : ℝ :=
  (onesInv x A s) ^ (-(1 / 2 : ℝ))

noncomputable def wVec {n m : ℕ} (x : Fin m → Fin n → ℝ) (A : Finset (Fin m))
    (s : Fin m → ℝ) (i : A) : ℝ :=
  angA x A s * ∑ j : A, (gramA x A s)⁻¹ i j

noncomputable def equiVec {n m : ℕ} (x : Fin m → Fin n → ℝ) (A : Finset (Fin m))
    (s : Fin m → ℝ) (k : Fin n) : ℝ :=
  ∑ i : A, (s i.1 * x i.1 k) * wVec x A s i

noncomputable def aVec {n m : ℕ} (x : Fin m → Fin n → ℝ) (A : Finset (Fin m))
    (s : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ k : Fin n, x j k * equiVec x A s k

noncomputable def corrStep {n m : ℕ} (x : Fin m → Fin n → ℝ) (y μ : Fin n → ℝ)
    (A : Finset (Fin m)) (s : Fin m → ℝ) (γ : ℝ) (j : Fin m) : ℝ :=
  curCorr x y μ j - γ * aVec x A s j

noncomputable def candSet {n m : ℕ} (x : Fin m → Fin n → ℝ) (y μ : Fin n → ℝ)
    (A : Finset (Fin m)) (s : Fin m → ℝ) (C : ℝ) : Set ℝ :=
  {r | ∃ j : Fin m, j ∉ A ∧
    ((r = (C - curCorr x y μ j) / (angA x A s - aVec x A s j) ∧ 0 < r) ∨
     (r = (C + curCorr x y μ j) / (angA x A s + aVec x A s j) ∧ 0 < r))}

def claim_1 : Prop :=
  ∀ (n m : ℕ) (x : Fin m → Fin n → ℝ) (y μ : Fin n → ℝ),
    (∑ i : Fin n, y i = 0) →
    (∀ j : Fin m, ∑ i : Fin n, x j i = 0) →
    (∀ j : Fin m, ∑ i : Fin n, (x j i) ^ 2 = 1) →
    LinearIndependent ℝ x →
    ∀ (C : ℝ), 0 < C →
      (∀ j : Fin m, |curCorr x y μ j| ≤ C) →
      (∃ j : Fin m, |curCorr x y μ j| = C) →
      ∀ (A : Finset (Fin m)), (∀ j : Fin m, j ∈ A ↔ |curCorr x y μ j| = C) →
        A.Nonempty → (∃ j : Fin m, j ∉ A) →
        ∀ (s : Fin m → ℝ), (∀ j : Fin m, j ∈ A → s j = Real.sign (curCorr x y μ j)) →
          ∀ γhat : ℝ, γhat ∈ candSet x y μ A s C →
            (∀ r ∈ candSet x y μ A s C, γhat ≤ r) →
            (0 < γhat ∧
              (∃ j : Fin m, j ∉ A ∧
                |corrStep x y μ A s γhat j| = C - γhat * angA x A s)) ∧
            (∀ γ : ℝ, 0 < γ →
              (∃ j : Fin m, j ∉ A ∧ |corrStep x y μ A s γ j| = C - γ * angA x A s) →
              γhat ≤ γ) ∧
            (∃ jhat : Fin m, jhat ∉ A ∧
              (γhat = (C - curCorr x y μ jhat) / (angA x A s - aVec x A s jhat) ∨
                γhat = (C + curCorr x y μ jhat) / (angA x A s + aVec x A s jhat)) ∧
              (∀ j : Fin m,
                |corrStep x y μ A s γhat j| = C - γhat * angA x A s ↔
                  j ∈ A ∨ j = jhat)) ∧
            ((∀ j : Fin m, |corrStep x y μ A s γhat j| ≤ C - γhat * angA x A s) ∧
              (∃ j : Fin m, |corrStep x y μ A s γhat j| = C - γhat * angA x A s))

end Audit.A3271s31
