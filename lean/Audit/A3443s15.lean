import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s15

noncomputable def codewordCL (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Module.Free K L] (β θ : L) (n : ℕ) (i : Fin n) : K :=
  Algebra.trace K L (β * θ ^ i.val)

noncomputable def hammingWeightCL (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Module.Free K L] [DecidableEq K]
    (β θ : L) (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => codewordCL K L β θ n i ≠ 0)).card

def claim_1 : Prop :=
  ∀ (p s m N : ℕ), Nat.Prime p → 0 < s → 0 < m → 1 < N →
    N ∣ ((p ^ s) ^ m - 1) →
    ∀ (K L : Type) [Field K] [Field L] [Algebra K L]
      [FiniteDimensional K L] [Module.Free K L] [Fintype K] [Fintype L]
      [DecidableEq K] [DecidableEq L],
      Fintype.card K = p ^ s → Fintype.card L = (p ^ s) ^ m →
      ∀ α β : L, α ≠ 0 → (∀ x : L, x ≠ 0 → ∃ k : ℕ, x = α ^ k) →
        ((p ^ s - 1) / Nat.gcd (p ^ s - 1)
          (N / Nat.gcd (((p ^ s) ^ m - 1) / (p ^ s - 1)) N)) ∣
          hammingWeightCL K L β (α ^ N) (((p ^ s) ^ m - 1) / N)

end Audit.A3443s15
