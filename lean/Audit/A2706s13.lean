import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s13

def claim_1 : Prop :=
  ∀ (q n k : ℕ) (K : Type) [Field K] [Fintype K] [Algebra (ZMod q) K],
    Nat.Prime q → 0 < n → Fintype.card K = q ^ n →
    ∀ (α : K), α ≠ 0 → orderOf α = q ^ n - 1 →
    ∀ (X : Submodule (ZMod q) K), Module.finrank (ZMod q) X = k →
    ∀ (xs : Finset (ZMod (q ^ n - 1))),
      xs.card = q ^ k - 1 →
      (∀ y : K, y ∈ X ↔ y = 0 ∨ ∃ x ∈ xs, y = α ^ x.val) →
      ∀ y : K,
        y ∈ Submodule.map ((LinearMap.mul (ZMod q) K) α) X ↔
          y = 0 ∨ ∃ x ∈ xs, y = α ^ (x + 1).val

end Audit.A2706s13
