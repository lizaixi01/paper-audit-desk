import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s13

def isPcN {K : Type} [Field K] (c : K) (F : K → K) : Prop :=
  ∀ a : K, Function.Bijective (fun x => F (x + a) - c * F x)

def claim_1 : Prop :=
  ∀ (p m n q : Nat) (L K : Type) [Field L] [Field K] [Fintype L] [Fintype K]
    [Algebra L K],
    Nat.Prime p → 0 < m → 0 < n → q = p ^ m → Nat.card L = q → Nat.card K = q ^ n →
    ∀ (trace : K → L),
      (∀ x y : K, trace (x + y) = trace x + trace y) →
      (∀ (r : L) (x : K), trace (r • x) = r * trace x) →
      ∀ (φ : K → K) (g : Polynomial K) (u c : L),
        u ≠ 0 → c ≠ 1 → φ 1 ≠ 0 →
        (∃ P : Polynomial K,
          (∀ x : K, φ x = P.eval x) ∧
          (∀ x y : K, φ (x + y) = φ x + φ y) ∧
          (∀ (r : L) (x : K), φ (r • x) = r • φ x)) →
        (isPcN (algebraMap L K c)
          (fun x => algebraMap L K u * φ x +
            g.eval (algebraMap L K (trace x)) ^ q -
            g.eval (algebraMap L K (trace x))) ↔
          ∀ x : K, (φ x = 0 ∧ trace x = 0) ↔ x = 0)

end Audit.A3475s13
