import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s12

def claim_1 : Prop :=
  ∀ (m n : ℕ) (q K : Type*)
    [Field q] [Fintype q] [Field K] [Fintype K] [Algebra q K],
    Fintype.card q = 2 ^ m →
    Fintype.card K = Fintype.card q ^ n →
    ∀ (φ ψ : K →ₗ[q] K) (g h : Polynomial K),
      (∀ x ∈ Set.range (fun y => ψ y),
        ∃ z : q, z ≠ 0 ∧ h.eval x = algebraMap q K z) →
      (∃ α : K, α ≠ 0 ∧
        {x : K | φ x = 0} ∩ {x : K | ψ x = 0} = {0, α}) →
      Set.BijOn (fun x => h.eval x * φ x + ψ (g.eval x))
        (Set.range (fun y => ψ y)) (Set.range (fun y => ψ y)) →
      ∀ b : K,
        Set.ncard {x : K | h.eval (ψ x) * φ x + g.eval (ψ x) = b} = 0 ∨
          Set.ncard {x : K | h.eval (ψ x) * φ x + g.eval (ψ x) = b} = 2

end Audit.A3475s12
