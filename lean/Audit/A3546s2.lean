import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s2

def PositiveVector (N : ℕ) : Type :=
  {v : ℕ → ℝ // ∀ i, i < N → 0 < v i}

def TriangleArray (N : ℕ) : Type :=
  {z : ℕ → ℕ → ℝ // ∀ k l, l ≤ k → k < N → 0 < z k l}

noncomputable def PkerDensity {N : ℕ} (γ : ℕ → ℝ)
    (y y' : PositiveVector N) : ℝ :=
  (∏ i ∈ Finset.range (N - 1),
      Real.exp (-(y'.1 (i + 1) / y.1 i))) *
    ∏ j ∈ Finset.range N,
      ((Real.Gamma (γ j))⁻¹ * (y.1 j / y'.1 j) ^ (γ j) *
        Real.exp (-(y.1 j / y'.1 j)) / y'.1 j)

noncomputable def KkerDensity {N : ℕ} (θ : ℕ → ℝ)
    (z : TriangleArray N) : ℝ :=
  ∏ k ∈ Finset.range (N - 1),
    ∏ l ∈ Finset.range (k + 1),
      ((z.1 k l / z.1 (k + 1) l) ^ (θ (k + 1) - θ l) *
        Real.exp (-(z.1 k l / z.1 (k + 1) l) -
          (z.1 (k + 1) (l + 1) / z.1 k l)))

def Pker {N : ℕ} (γ : ℕ → ℝ)
    (y y' : PositiveVector N) : Prop :=
  (∀ j, j < N → 0 < γ j) ∧ PkerDensity γ y y' ≠ 0 ∧
    ∃ d : ℕ → ℝ,
      (∀ j, j < N → 0 < d j) ∧
        ∀ j, j < N → y'.1 j = d j * y.1 j

def Kker {N : ℕ} (θ : ℕ → ℝ)
    (y : PositiveVector N) (z : TriangleArray N) : Prop :=
  (∀ l, l < N → z.1 (N - 1) l = y.1 l) ∧ KkerDensity θ z ≠ 0

def Piker {N : ℕ} (γrow : ℕ → ℝ)
    (z z' : TriangleArray N) : Prop :=
  (∀ j, j < N → 0 < γrow j) ∧
    ∃ b : ℕ → ℝ, ∃ a : ℕ → ℕ → ℝ,
      (∀ k, k < N → 0 < b k) ∧
      (∀ k l, l ≤ k → k < N → 0 < a k l) ∧
      (∀ k, k < N → a k 0 = b k) ∧
      (∀ k l, l ≤ k → k + 1 < N →
        a (k + 1) (l + 1) =
          a (k + 1) l *
            (z.1 (k + 1) l * z'.1 k l) /
              (z'.1 (k + 1) l * z.1 k l)) ∧
      (∀ k l, l < k → k < N →
        z'.1 k l = a k l * (z.1 k l + z'.1 (k - 1) l)) ∧
      ∀ k, k < N → z'.1 k k = a k k * z.1 k k

def claim_1 : Prop :=
  ∀ (N n : ℕ), 0 < N → 0 < n →
  ∀ (θ : ℕ → ℝ) (hatθ : ℕ → ℝ) (γ : ℕ → ℕ → ℝ),
    (∀ j, j < N → θ j < 0) →
    (∀ m, 0 < hatθ m) →
    (∀ m j, m < n → j < N → γ m j = hatθ m + θ j) →
    (∀ m j, m < n → j < N → 0 < γ m j) →
    ∀ (y : PositiveVector N) (z : TriangleArray N),
      (∃ y' : PositiveVector N,
        Pker (fun j => γ (n - 1) j) y y' ∧ Kker θ y' z) ↔
      ∃ z' : TriangleArray N,
        Kker θ y z' ∧ Piker (fun j => γ (n - 1) j) z' z

end Audit.A3546s2
