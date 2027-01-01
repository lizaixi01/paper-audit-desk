import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s55

noncomputable def modeEnergy (N_l : ℕ) (τ s : ℝ) (a : Fin (N_l - 1) → ℝ) : ℝ :=
  (1 / (2 * τ)) *
    (s - Finset.prod Finset.univ (fun k : Fin (N_l - 1) => a k))

noncomputable def coordDeriv {m : ℕ} (f : (Fin m → ℝ) → ℝ) (i : Fin m) (x : Fin m → ℝ) : ℝ :=
  (fderiv ℝ f x) (Pi.single i (1 : ℝ))

def productExcept {m : ℕ} (a : Fin m → ℝ) (i : Fin m) : ℝ :=
  Finset.prod
    ((Finset.univ : Finset (Fin m)).filter (fun k : Fin m => k ≠ i))
    (fun k => a k)

def productExceptTwo {m : ℕ} (a : Fin m → ℝ) (i j : Fin m) : ℝ :=
  Finset.prod
    ((Finset.univ : Finset (Fin m)).filter (fun k : Fin m => k ≠ i ∧ k ≠ j))
    (fun k => a k)

noncomputable def mixedHessianG (N_l : ℕ) (τ s : ℝ) (a : Fin (N_l - 1) → ℝ)
    (i j : Fin (N_l - 1)) : ℝ :=
  (1 / τ) * productExcept a j * productExcept a i -
    (1 / τ) *
      (s - Finset.prod Finset.univ (fun k : Fin (N_l - 1) => a k)) *
      productExceptTwo a i j

noncomputable def claim_1 : Prop :=
  ∀ (N_l : ℕ), 0 < N_l →
  ∀ (τ s : ℝ), 0 < τ → 0 ≤ s →
  ∀ (a : Fin (N_l - 1) → ℝ),
  ∀ (i j : Fin (N_l - 1)), i ≠ j →
    coordDeriv
      (fun x => coordDeriv (modeEnergy N_l τ s) i x)
      j a =
    mixedHessianG N_l τ s a i j

end Audit.A10265s55
