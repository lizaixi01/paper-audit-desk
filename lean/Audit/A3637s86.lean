import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s86

open scoped Classical

abbrev GLMatrix (K : Type) [Field K] (n : ℕ) := (Matrix (Fin n) (Fin n) K)ˣ

def discreteNorm {K : Type} [Field K] (γ : K → ℝ) : Prop :=
  (∀ x, 0 ≤ γ x) ∧ (∀ x, γ x = 0 ↔ x = 0) ∧
  (∀ x y, γ (x * y) = γ x * γ y) ∧
  (∀ x y, γ (x+y) ≤ max (γ x) (γ y)) ∧
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x, γ x < 1 → γ x ≤ c

def uniformizer {K : Type} [Field K] (γ : K → ℝ) (π : K) : Prop :=
  π ≠ 0 ∧ γ π < 1 ∧ ∀ x, γ x < 1 ↔ ∃ y, γ y ≤ 1 ∧ x = π*y

def isUpper {K : Type} [Field K] {n : ℕ} (g : GLMatrix K n) : Prop :=
  ∀ i j : Fin n, j < i → g.val i j = 0

def isDiagonalPower {K : Type} [Field K] {n : ℕ} (π : K) (g : GLMatrix K n) : Prop :=
  (∀ i j : Fin n, i ≠ j → g.val i j = 0) ∧
    ∀ i : Fin n, ∃ e : ℤ, g.val i i = π^e

def isUnipotentUpper {K : Type} [Field K] {n : ℕ} (g : GLMatrix K n) : Prop :=
  isUpper g ∧ ∀ i : Fin n, g.val i i = 1

noncomputable def maxEntry {K : Type} [Field K] {n : ℕ} (γ : K → ℝ)
    (g : GLMatrix K n) : ℝ :=
  sSup (Set.range (fun ij : Fin n × Fin n => γ (g.val ij.1 ij.2)))

noncomputable def length {K : Type} [Field K] {n : ℕ} (γ : K → ℝ)
    (g : GLMatrix K n) : ℝ :=
  Real.log (max (maxEntry γ g) (maxEntry γ g⁻¹))

def restrictedLength {K : Type} [Field K] {n : ℕ} (γ : K → ℝ)
    (H : Subgroup (GLMatrix K n)) : Prop :=
  (∀ x y : H, length γ ((x⁻¹*y : H).val) = length γ (x.val⁻¹*y.val)) ∧
  (∀ x : H, 0 ≤ length γ x.val) ∧
  (∀ x : H, length γ x.val⁻¹ = length γ x.val) ∧
  length (n:=n) γ 1 = 0 ∧
  ∀ x y : H, length γ (x.val*y.val) ≤ length γ x.val + length γ y.val

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] (γ : K → ℝ), discreteNorm γ →
    ∀ π : K, uniformizer γ π → ∀ n : ℕ, 0 < n →
      ∃ D U T : Subgroup (GLMatrix K n),
        (∀ g, g ∈ T ↔ isUpper g) ∧
        (∀ g, g ∈ T ↔ ∃ d ∈ D, ∃ u ∈ U, d*u = g) ∧
        (∀ g, g ∈ D ↔ isDiagonalPower π g) ∧
        (∀ g, g ∈ U ↔ isUnipotentUpper g) ∧
        (∀ d ∈ D, ∀ u ∈ U, d*u*d⁻¹ ∈ U) ∧
        restrictedLength γ D ∧ restrictedLength γ U ∧ restrictedLength γ T

end Audit.A3637s86
