import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3424s1

noncomputable def cosetSize (q n i : ℕ) : ℕ :=
  sInf {ℓ : ℕ | 0 < ℓ ∧ (q ^ ℓ * i) % n = i % n}

def cyclotomicCoset (q n i : ℕ) : Set ℕ :=
  {j : ℕ | ∃ k : ℕ, k < cosetSize q n i ∧ j % n = (q ^ k * i) % n}

noncomputable def bchCode {K : Type} {F : Type} [Field K] [Field F] [Algebra K F]
    (α : F) (n δ : ℕ) : Submodule K (Polynomial K) := by
  classical
  exact Submodule.span K
    {f : Polynomial K | f.natDegree < n ∧
      ∀ i : ℕ, 1 ≤ i → i < δ →
        Polynomial.eval₂ (algebraMap K F) (α ^ i) f = 0}

def claim_1 : Prop :=
  ∀ (p q : ℕ) (r : ℕ), Nat.Prime p → 1 ≤ r → q = p ^ r →
    ∀ m : ℕ, 1 < m →
      ∀ (K : Type) (F : Type) [Field K] [Field F] [Algebra K F] [Fintype K] [Fintype F],
        Fintype.card K = q → Fintype.card F = q ^ m →
          ∀ α : F, IsPrimitiveRoot α (q ^ m - 1) →
            ∀ δ δ' : ℕ, 2 ≤ δ → δ < q ^ m - 1 →
              2 ≤ δ' → δ' < q ^ m - 1 → δ ≠ δ' →
              δ ∈ cyclotomicCoset q (q ^ m - 1) δ' →
              bchCode (K := K) (F := F) α (q ^ m - 1) δ =
                bchCode (K := K) (F := F) α (q ^ m - 1) δ'

end Audit.A3424s1
