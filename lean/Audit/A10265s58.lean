import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s58

noncomputable def modeProduct (n : ℕ) (a : Fin (n - 1) → ℝ) : ℝ :=
  Finset.prod (Finset.univ : Finset (Fin (n - 1))) (fun k => a k)

noncomputable def modeProductExcept (n : ℕ) (a : Fin (n - 1) → ℝ)
    (i : Fin (n - 1)) : ℝ :=
  Finset.prod (Finset.erase (Finset.univ : Finset (Fin (n - 1))) i) (fun k => a k)

noncomputable def modeProductExceptTwo (n : ℕ) (a : Fin (n - 1) → ℝ)
    (i j : Fin (n - 1)) : ℝ :=
  Finset.prod
    (Finset.erase
      (Finset.erase (Finset.univ : Finset (Fin (n - 1))) i) j)
    (fun k => a k)

def constantMode (n : ℕ) (a : ℝ) : Fin (n - 1) → ℝ :=
  fun _ => a

noncomputable def modeGradientEntry (n : ℕ) (τ s : ℝ)
    (a : Fin (n - 1) → ℝ) (i : Fin (n - 1)) : ℝ :=
  (-(1 / τ)) * (s - modeProduct n a) * modeProductExcept n a i

noncomputable def modeHessianOffDiag (n : ℕ) (τ s : ℝ)
    (a : Fin (n - 1) → ℝ) (i j : Fin (n - 1)) : ℝ :=
  (1 / τ) * modeProductExcept n a j * modeProductExcept n a i
    - (1 / τ) * (s - modeProduct n a) * modeProductExceptTwo n a i j

noncomputable def modeHessianDiag (n : ℕ) (τ s : ℝ)
    (a : Fin (n - 1) → ℝ) (i : Fin (n - 1)) : ℝ :=
  (1 / τ) * (modeProductExcept n a i) ^ 2

def claim_1 : Prop :=
  ∀ (n : ℕ) (τ s a : ℝ), 3 ≤ n → 0 < τ → 0 ≤ s →
    (∀ i : Fin (n - 1),
      modeGradientEntry n τ s (constantMode n a) i
        = (-(1 / τ)) * (s - a ^ (n - 1)) * a ^ (n - 2)) ∧
    (∀ i j : Fin (n - 1), i ≠ j →
      modeHessianOffDiag n τ s (constantMode n a) i j
        = (2 / τ) * a ^ (2 * n - 4) - (1 / τ) * s * a ^ (n - 3)) ∧
    (∀ i : Fin (n - 1),
      modeHessianDiag n τ s (constantMode n a) i
        = (1 / τ) * a ^ (2 * n - 4))

end Audit.A10265s58
