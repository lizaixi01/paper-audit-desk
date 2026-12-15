import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s29

def tr42 {K : Type} [Field K] (x : K) : K :=
  ∑ i ∈ Finset.range 42, x ^ (2 ^ i : ℕ)

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [CharP K 2], Fintype.card K = 2 ^ 42 →
    ∀ α : K, IsPrimitiveRoot α (2 ^ 42 - 1) →
      let θ := α ^ (49 : ℕ)
      let n := (2 ^ 42 - 1) / 49
      let w : K → ℕ := by
        classical
        exact fun β =>
          (Finset.univ.filter fun i : Fin n => tr42 (β * θ ^ (i : ℕ)) ≠ 0).card
      n = 89756051247 ∧
      (∀ β : K, w β ∈
        ({0, 44877307904, 44877832192, 44877979648, 44878086144, 44878356480} : Finset ℕ)) ∧
      Fintype.card {β : K // w β = 0} = 1 ∧
      Fintype.card {β : K // w β = 44877307904} = 1 ∧
      Fintype.card {β : K // w β = 44877832192} = 3 ∧
      Fintype.card {β : K // w β = 44877979648} = 21 ∧
      Fintype.card {β : K // w β = 44878086144} = 21 ∧
      Fintype.card {β : K // w β = 44878356480} = 3 ∧
      (∀ β β' : K,
        (∀ i : Fin n, tr42 (β * θ ^ (i : ℕ)) = tr42 (β' * θ ^ (i : ℕ))) → β = β') ∧
      ∀ β : K, β ≠ 0 → 44877307904 ≤ w β

end Audit.A3443s29
