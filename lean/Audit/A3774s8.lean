import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s8

noncomputable def cdDelta {K : Type} [Field K] [Fintype K] (F : K → K) (c a b : K) : ℕ :=
  {x : K | F (x + a) - c * F x = b}.ncard

noncomputable def cOmega {K : Type} [Field K] [Fintype K] (F : K → K) (c : K) (i : ℕ) : ℕ :=
  {b : K | cdDelta F c 1 b = i}.ncard

noncomputable def cDiffUniformity {K : Type} [Field K] [Fintype K] (F : K → K) (c : K) : ℕ :=
  sSup {cdDelta F c a b | (a : K) (b : K) (_ : c ≠ 1 ∨ a ≠ 0)}

def claim_1 : Prop :=
  ∀ (p n : ℕ), Nat.Prime p → 1 ≤ n →
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = p ^ n →
  ∀ c : K, c * c + 1 = 0 →
  p % 4 = 1 → ∀ a b : ℤ, (p : ℤ) = a ^ 2 + b ^ 2 → Even b → (a + b) % 4 = 1 →
  (p % 8 = 1 ∨ (p % 8 = 5 ∧ Even n)) →
    let F : K → K := fun x => x ^ ((p ^ n + 1) / 2)
    let g : ℤ := ((⟨a, b⟩ : GaussianInt) ^ n + (⟨a, -b⟩ : GaussianInt) ^ n).re
    (cOmega F c 0 : ℚ) = ((p : ℚ) ^ n + (g : ℚ) + 5) / 8 ∧
    (cOmega F c 1 : ℚ) = (3 * (p : ℚ) ^ n - (g : ℚ) - 5) / 4 ∧
    (cOmega F c 2 : ℚ) = ((p : ℚ) ^ n + (g : ℚ) + 5) / 8 ∧
    (∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ 2 → cOmega F c i = 0) ∧
    cDiffUniformity F c = 2

end Audit.A3774s8
