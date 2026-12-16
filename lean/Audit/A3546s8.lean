import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3546s8

def triIdx (N : ℕ) : Type := {p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ N}

def Tri (N : ℕ) : Type := triIdx N → ℝ

def tAt {N : ℕ} (t : Tri N) (k l : ℕ) : ℝ :=
  if h : 1 ≤ l ∧ l ≤ k ∧ k ≤ N then t ⟨(k, l), h⟩ else 0

def rowSum {N : ℕ} (t : Tri N) (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 k, tAt t k l

def W0 (N : ℕ) (t : Tri N) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ N → tAt t N i = 0

noncomputable def F0 (N : ℕ) (t : Tri N) : ℝ :=
  - ∑ k ∈ Finset.Icc 1 (N - 1), ∑ l ∈ Finset.Icc 1 k,
      (Real.exp (tAt t k l - tAt t (k + 1) l) +
        Real.exp (tAt t (k + 1) (l + 1) - tAt t k l))

def convexComb {N : ℕ} (a b : ℝ) (t s : Tri N) : Tri N :=
  fun i => a * t i + b * s i

def claim_1 : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    (∀ t s : Tri N, W0 N t → W0 N s → t ≠ s →
      ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        F0 N (convexComb a b t s) > a * F0 N t + b * F0 N s) ∧
    ∃ t0 : Tri N, W0 N t0 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ N → rowSum t0 k = 0) ∧
      (∀ t : Tri N, W0 N t → F0 N t ≤ F0 N t0) ∧
      (∀ t : Tri N, W0 N t → F0 N t = F0 N t0 → t = t0)

end Audit.A3546s8
