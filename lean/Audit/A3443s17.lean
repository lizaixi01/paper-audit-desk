import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s17

def claim_1 : Prop :=
  ∀ (p s m N : ℕ), Nat.Prime p → 0 < s → 0 < m → 0 < N → N ∣ (p ^ s) ^ m - 1 →
    ∀ (Fq Fr : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq]
      [Field Fr] [Fintype Fr] [DecidableEq Fr] [Algebra Fq Fr],
      Fintype.card Fq = p ^ s → Fintype.card Fr = (p ^ s) ^ m →
      ∀ (α : Fr), IsPrimitiveRoot α ((p ^ s) ^ m - 1) →
        let q := p ^ s
        let r := q ^ m
        let n := (r - 1) / N
        let θ := α ^ N
        let C : Submodule Fq (Fin n → Fq) :=
          LinearMap.range
            (LinearMap.pi fun i : Fin n =>
              (Algebra.trace Fq Fr).comp (LinearMap.mulRight Fq (θ ^ i.val)))
        (Module.finrank Fq C = m ∧ ∃ w : ℕ, ∀ c ∈ C, c ≠ 0 → hammingNorm c = w) ↔
          Nat.gcd ((r - 1) / (q - 1)) N = 1

end Audit.A3443s17
