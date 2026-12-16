import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s7

open Complex in
noncomputable def claim1_c (N : ℕ) (Ω : Finset (ZMod N)) (u : ZMod N) : ℂ :=
  ∑ ω ∈ Ω, Complex.exp (2 * Real.pi * Complex.I * (ω.val : ℂ) * (u.val : ℂ) / (N : ℂ))

noncomputable def claim1_H0 (N : ℕ) (Ω : Finset (ZMod N)) (T : Finset (ZMod N)) :
    Matrix T T ℂ :=
  fun t t' => if t = t' then 0 else claim1_c N Ω (t.val - t'.val)

noncomputable def claim1_stirling (m k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
    (fun p => p.parts.card = k)).card

noncomputable def claim1_F (m : ℕ) (τ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m,
    ((Nat.factorial (k - 1) : ℕ) : ℝ) * (claim1_stirling m k : ℝ) *
      (-1 : ℝ) ^ (m - k) * τ ^ k

noncomputable def claim1_tA (N : ℕ) [NeZero N] (n : ℕ) [NeZero (2 * n)]
    (t : Fin (2 * n) → ZMod N) (A' : Finset (Fin (2 * n))) : ZMod N :=
  ∑ a ∈ A', (t a - t (a + 1))

noncomputable def claim1_E (N : ℕ) [NeZero N] (τ : ℝ) (g : Finset (ZMod N) → ℂ) : ℂ :=
  ∑ Ω ∈ (Finset.univ : Finset (ZMod N)).powerset,
    (∏ _k ∈ Ω, (τ : ℂ)) * (∏ _k ∈ (Finset.univ : Finset (ZMod N)) \ Ω, (1 - τ : ℂ)) * g Ω

def claim_1 : Prop :=
  ∀ (N : ℕ) [NeZero N] (τ : ℝ) (_hτ0 : 0 ≤ τ) (_hτ1 : τ < 1)
    (T : Finset (ZMod N)) (n : ℕ) [NeZero (2 * n)],
    claim1_E N τ (fun Ω => ((claim1_H0 N Ω T) ^ (2 * n)).trace) =
      ∑ p ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin (2 * n))))),
        ∑ t ∈ (Finset.univ : Finset (Fin (2 * n) → ZMod N)).filter
          (fun t => (∀ j : Fin (2 * n), t j ∈ T) ∧
            (∀ j : Fin (2 * n), t j ≠ t (j + 1)) ∧
            (∀ A' ∈ p.parts, claim1_tA N n t A' = 0)),
          ((N : ℂ) ^ p.parts.card *
            ∏ A' ∈ p.parts, (claim1_F A'.card τ : ℂ))

end Audit.A3370s7
