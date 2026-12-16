import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s12

def IsTwoToOne {L : Type*} [Field L] [Fintype L] (f : L → L) : Prop :=
  ∀ y : L, ∃ x1 x2 : L, x1 ≠ x2 ∧ f x1 = y ∧ f x2 = y ∧
    ∀ x : L, f x = y → x = x1 ∨ x = x2

def claim_1 : Prop :=
  ∀ (m n : ℕ) (K L : Type*) [Field K] [Field L] [Fintype K] [Fintype L]
      [Algebra K L],
    Fintype.card K = 2 ^ m →
    Fintype.card L = (2 ^ m) ^ n →
    ∀ (φ ψ : L →ₗ[K] L) (g h : Polynomial L),
      (∀ x : L, ∃ k : K, k ≠ 0 ∧ algebraMap K L k = Polynomial.eval (ψ x) h) →
      ∀ α : L, α ≠ 0 →
        ((LinearMap.ker φ ⊓ LinearMap.ker ψ : Submodule K L) : Set L) = {0, α} →
        Set.BijOn (fun x : L => Polynomial.eval x h * φ x + ψ (Polynomial.eval x g))
          (Set.range ψ) (Set.range ψ) →
        IsTwoToOne (fun x : L => Polynomial.eval (ψ x) h * φ x +
          Polynomial.eval (ψ x) g)

end Audit.A3475s12
