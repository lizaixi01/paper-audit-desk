import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s1

def claim_1 : Prop :=
  ∀ (p q m n s δ : ℕ) (E Fq Fs Fn : Type) [Field E] [Field Fq] [Field Fs] [Field Fn]
    [Fintype E] [Fintype Fq] [Fintype Fs] [Fintype Fn]
    [Algebra Fq E] [Algebra Fs E] [Algebra Fn E] [Algebra Fq Fs] [Algebra Fq Fn]
    [IsScalarTower Fq Fs E] [IsScalarTower Fq Fn E],
    Nat.Prime p → 0 < m → q = p ^ m → 0 < n → 0 < s → 0 < δ →
    Nat.gcd n s = 1 → δ < n →
    Fintype.card Fq = q → Fintype.card Fs = q ^ s →
    Fintype.card Fn = q ^ n → Fintype.card E = q ^ (s * n) →
    Function.Injective (algebraMap Fq E) →
    Function.Injective (algebraMap Fs E) →
    Function.Injective (algebraMap Fn E) →
    Function.Injective (algebraMap Fq Fs) →
    Function.Injective (algebraMap Fq Fn) →
    ∀ U : Submodule Fs E, Module.finrank Fs U = δ →
      Module.finrank Fq
        ↥(((U.restrictScalars Fq) ⊓ ((Algebra.linearMap Fn E).range.restrictScalars Fq)) : Submodule Fq E) ≤ δ

end Audit.A3075s1
