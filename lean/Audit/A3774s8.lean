import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3774s8

noncomputable def cdDelta {K : Type} [Field K] [Fintype K] (F : K → K) (c a b : K) : ℕ :=
  {x : K | F (x + a) - c * F x = b}.ncard

noncomputable def cOmega {K : Type} [Field K] [Fintype K] (F : K → K) (c : K) (i : ℕ) : ℕ :=
  {b : K | cdDelta F c 1 b = i}.ncard

def claim_1 : Prop :=
  ∀ (p : ℕ), Nat.Prime p → p % 4 = 1 →
    ∀ (n : ℕ), (p % 8 = 1 ∨ (p % 8 = 5 ∧ Even n)) →
      ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = p ^ n →
        ∀ (a b : ℤ), (p : ℤ) = a ^ 2 + b ^ 2 → Even b → (a + b) % 4 = 1 →
          ∀ c : K, c * c + 1 = 0 →
            let F : K → K := fun x => x ^ ((p ^ n + 1) / 2)
            let A : K := (a : K) + (b : K) * c
            let B : K := (a : K) - (b : K) * c
            (8 : K) * ((cOmega F c 0 : ℕ) : K) = (p ^ n : K) + A ^ n + B ^ n + 5 ∧
              (4 : K) * ((cOmega F c 1 : ℕ) : K) = 3 * (p ^ n : K) - A ^ n - B ^ n - 5 ∧
              (8 : K) * ((cOmega F c 2 : ℕ) : K) = (p ^ n : K) + A ^ n + B ^ n + 5

end Audit.A3774s8
