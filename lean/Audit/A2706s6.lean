import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s6

def rho (q n : ℕ) (hn : 0 < n) (x : ℕ) : ℕ :=
  ((Finset.range n).image (fun i => (x * q ^ i) % (q ^ n - 1))).min'
    (Finset.Nonempty.image (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hn)) _)

def invF {K F : Type} [Field K] [Field F] [Algebra K F]
    (q n : ℕ) (hn : 0 < n) (α : F) (X : Submodule K F) : Set ℕ :=
  { r | ∃ x : ℕ, x < q ^ n - 1 ∧ α ^ x ∈ X ∧ r = rho q n hn x }

def claim_1 : Prop :=
  ∀ (q n k : ℕ) (hq : Nat.Prime q) (hn : 0 < n)
    (K F : Type) [Field K] [Fintype K] [Field F] [Fintype F] [Algebra K F],
    Fintype.card K = q →
    Fintype.card F = q ^ n →
    ∀ (α : F), IsPrimitiveRoot α (q ^ n - 1) →
    ∀ (X Y : Submodule K F),
      Module.finrank K X = k →
      Module.finrank K Y = k →
      (∃ σ : F ≃ₐ[K] F, X.map (σ : F →ₗ[K] F) = Y) →
      invF q n hn α X = invF q n hn α Y

end Audit.A2706s6
