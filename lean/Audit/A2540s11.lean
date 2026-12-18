import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2540s11

open Finset

noncomputable def boxScale (k : ℕ) : ℝ :=
  1 / ((2 : ℝ)^k * ((k+4).factorial : ℝ))

def shiftsInBox (k N : ℕ) (t : ℤ) : Prop :=
  boxScale k * (N : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ 2 * boxScale k * (N : ℝ)

def delta (m : ℕ) (h : Fin m → ℤ) : ℕ :=
  ∏ i : Fin m, ∏ j ∈ Ioi i, (h i - h j).natAbs

noncomputable def moment (τ : ℤ → ℝ) (q : ℝ) (N : ℕ) : ℝ :=
  (∑ t ∈ (Icc (-(N : ℤ)) (N : ℤ)).filter (fun z => z ≠ 0), (τ t)^q) / (2 * (N : ℝ))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ k m : ℕ, 3 ≤ k → 1 ≤ m →
    ∀ err : ℕ → ℝ, (∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℕ, p.Prime → |err p| ≤ M * (p : ℝ)^(-(1/2 : ℝ))) →
    ∃ τ : ℤ → ℝ,
      (∀ t, 0 ≤ τ t) ∧ (∀ t, t ≠ 0 → 1 ≤ τ t) ∧
      (∃ N₀ : ℕ, ∀ N : ℕ, N.Prime → N₀ ≤ N →
        ∀ h : Fin m → ℤ, Function.Injective h → (∀ i, shiftsInBox k N (h i)) →
        (∏ p ∈ (delta m h).primeFactors, (1 + err p)) ≤
          ∑ i : Fin m, ∑ j ∈ Ioi i, τ (h i - h j)) ∧
      (∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → moment τ q N ≤ C)

end Audit.A2540s11
