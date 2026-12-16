import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s1

def enc {K : Type} [Field K] {n k : ℕ} (c : Fin n → (Fin k → K)) (x : Fin k → K) : Fin n → K :=
  fun i => ∑ j, c i j * x j

noncomputable def wt {K : Type} [Field K] {n : ℕ} (y : Fin n → K) : ℕ :=
  {i : Fin n | y i ≠ 0}.ncard

noncomputable def hasDist {K : Type} [Field K] {n k : ℕ} (c : Fin n → (Fin k → K)) (d : ℕ) : Prop :=
  (∀ x : Fin k → K, x ≠ 0 → d ≤ wt (enc c x)) ∧
  ∃ x : Fin k → K, x ≠ 0 ∧ wt (enc c x) = d

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] (n k d : ℕ) (c : Fin n → (Fin k → K)),
    Module.rank K (Submodule.span K (Set.range c)) = (k : Cardinal) →
    (hasDist c d ↔
      ∀ S : Finset (Fin k → K),
        (∀ v ∈ S, ∃ i, c i = v) →
        Module.rank K (Submodule.span K (S : Set (Fin k → K))) ≤ ((k - 1 : ℕ) : Cardinal) →
        S.card ≤ n - d)

end Audit.A3755s1
