import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5113s1

open scoped Classical

abbrev Signal (n : ℕ) := Fin (n+1) → ℂ

noncomputable def fourier {n : ℕ} (f : Signal n) (k : Fin (n+1)) : ℂ :=
  ∑ t : Fin (n+1), f t * Complex.exp
    (-Complex.I * (2 * (Real.pi : ℂ) * (k.val : ℂ) / ((n : ℂ) + 1)) * (t.val : ℂ))

noncomputable def variation {n : ℕ} (f : Signal n) : ℝ :=
  ∑ t : Fin (n+1), ‖f t - f (t - 1)‖

noncomputable def jumps {n : ℕ} (f : Signal n) : ℕ :=
  (Finset.univ.filter fun t => f t ≠ f (t - 1)).card

def tvUnique {n : ℕ} (f : Signal n) (Ω : Finset (Fin (n+1))) :=
  ∀ g : Signal n, (∀ k ∈ Ω, fourier g k = fourier f k) →
    variation g ≤ variation f → g = f

noncomputable def success {n : ℕ} (f : Signal n) (τ : ℝ) : ℝ :=
  ∑ Ω : Finset (Fin (n+1)), if tvUnique f Ω then
    τ ^ Ω.card * (1-τ) ^ (n+1-Ω.card) else 0

def claim_1 : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, 0 < C ∧
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n+1 →
      ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ f : Signal n,
        (jumps f : ℝ) ≤ α * (Real.log ((n : ℝ)+1))⁻¹ * τ * ((n : ℝ)+1) →
        (∑ t, f t) = fourier f 0 →
        1 - C * ((n : ℝ)+1) ^ (-M) ≤ success f τ

end Audit.A5113s1
