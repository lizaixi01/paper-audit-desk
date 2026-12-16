import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s14

open scoped BigOperators

abbrev F3 (N : ℕ) := Fin N → ZMod 3

noncomputable def character (t : ZMod 3) : ℂ :=
  Complex.exp ((2 * Real.pi * Complex.I / 3) * (t.val : ℂ))

def dotProduct {N : ℕ} (x y : F3 N) : ZMod 3 :=
  ∑ i, x i * y i

noncomputable def fourier {N : ℕ} (A : Finset (F3 N)) (x : F3 N) : ℂ :=
  (3 ^ N : ℂ)⁻¹ * ∑ a ∈ A, character (dotProduct a x)

def IsCapSet {N : ℕ} (A : Finset (F3 N)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 → a = b

noncomputable def density {N : ℕ} (A : Finset (F3 N)) : ℝ :=
  (A.card : ℝ) / (3 ^ N : ℝ)

noncomputable def spectrum {N : ℕ} (A : Finset (F3 N)) (k : ℝ) : Finset (F3 N) :=
  Finset.univ.filter (fun x => x ≠ 0 ∧ k * density A ^ 2 ≤ ‖fourier A x‖)

def claim_1 : Prop :=
  ∀ (N : ℕ), 0 < N →
    ∀ (ε : ℝ), 0 < ε →
      ∃ (A : Finset (F3 N)),
        IsCapSet A ∧
        (3 ^ N : ℝ) / (N : ℝ) ^ (1 + ε) ≤ density A ∧
        ∃ (k C₁ C₂ C₃ C₄ : ℝ),
          0 < k ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧
          (C₁ * density A ^ 3 ≤
            ∑ x ∈ Finset.univ.filter (fun x : F3 N => x ≠ 0),
              ‖fourier A x‖ ^ 3) ∧
          (C₂ * density A ^ 3 ≤
            ∑ x ∈ spectrum A k, ‖fourier A x‖ ^ 3) ∧
          ((N : ℝ) ^ 3 ≤ C₃ * (spectrum A k).card) ∧
          ((spectrum A k).card ≤ C₄ * (N : ℝ) ^ (3 + 3 * ε))

end Audit.A3490s14
