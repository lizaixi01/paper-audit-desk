import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s29

noncomputable def codeFun {K : Type} [Field K] [Algebra (ZMod 2) K] (α β : K)
    (i : Fin 89756051247) : ZMod 2 :=
  Algebra.trace (ZMod 2) K (β * (α ^ 49) ^ i.val)

noncomputable def hammingWt {K : Type} [Field K] [Algebra (ZMod 2) K] (α β : K) : ℕ :=
  (Finset.univ.filter (fun i : Fin 89756051247 => codeFun α β i ≠ 0)).card

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K],
    (Nat.Prime 2 ∧ Fintype.card K = 2 ^ 42 ∧ Module.finrank (ZMod 2) K = 42 ∧
      1 < 49 ∧ 49 ∣ 2 ^ 42 - 1 ∧ (2 ^ 42 - 1) / 49 = 89756051247 ∧
      89756051247 * 49 = 2 ^ 42 - 1) →
    ∃ α : K,
      (∀ u : K, u ≠ 0 → ∃ k : ℕ, α ^ k = u) ∧
      Function.Injective (fun β : K => fun i : Fin 89756051247 => codeFun α β i) ∧
      (∀ β : K, β ≠ 0 → 44877307904 ≤ hammingWt α β) ∧
      (∃ β : K, β ≠ 0 ∧ hammingWt α β = 44877307904) ∧
      (∑ β : K, (Polynomial.X : Polynomial ℤ) ^ (hammingWt α β) =
        1 + Polynomial.X ^ 44877307904 +
          3 * Polynomial.X ^ 44877832192 +
          21 * Polynomial.X ^ 44877979648 +
          21 * Polynomial.X ^ 44878086144 +
          3 * Polynomial.X ^ 44878356480)

end Audit.A3443s29
