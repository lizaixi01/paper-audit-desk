import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s27

def hammingWeight {n : ℕ} {K : Type*} [Zero K] [DecidableEq K] (c : Fin n → K) : ℕ :=
  (Finset.univ.filter (fun i => c i ≠ 0)).card

def claim_1 : Prop :=
  ∀ (p s : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] [DecidableEq K] [DecidableEq L]
    [Fintype K] [Fintype L],
    Nat.Prime p → 0 < s → p ^ s = 7 → Fintype.card K = 7 → Fintype.card L = 343 →
    Module.finrank K L = 3 →
    ∀ α : L, α ≠ 0 → (∀ x : L, x ≠ 0 → ∃ k : ℕ, α ^ k = x) →
    let θ : L := α ^ 18
    let codeFun : L → (Fin 19 → K) := fun β i => Algebra.trace K L (β * θ ^ i.val)
    let code : Finset (Fin 19 → K) := Finset.univ.image codeFun
    3 * (7 - 1) = 18 ∧
    (343 - 1) / 18 = 19 ∧
    Module.finrank K ↥(Submodule.span K ((code : Set (Fin 19 → K)))) = 3 ∧
    (∀ c ∈ code, c ≠ 0 → 15 ≤ hammingWeight c) ∧
    (∃ c ∈ code, c ≠ 0 ∧ hammingWeight c = 15) ∧
    (∑ c ∈ code, (Polynomial.X : Polynomial ℤ) ^ hammingWeight c) =
      1 + 114 * Polynomial.X ^ 15 + 114 * Polynomial.X ^ 16 + 114 * Polynomial.X ^ 27

end Audit.A3443s27
