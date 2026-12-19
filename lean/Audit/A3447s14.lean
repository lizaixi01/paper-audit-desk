import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3447s14

open scoped BigOperators

def uniformity {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (P : K → K) (c : K) : ℕ :=
  (Finset.univ : Finset (K × K)).sup fun z =>
    (Finset.univ.filter fun x => P (x + z.1) - c * P x = z.2).card

def traceValue {K : Type} [Field K] (q n : ℕ) (x : K) : K :=
  ∑ j ∈ Finset.range n, x ^ (q ^ j)

def subfieldPoints {K : Type} [Field K] (q : ℕ) : Set K :=
  {x | x ^ q = x}

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (p m n : ℕ), Nat.Prime p ∧ 0 < m ∧ 0 < n →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K = (p ^ m) ^ n →
      ∀ (u : K) (g : Polynomial K),
        u ∈ subfieldPoints (p ^ m) → u ≠ 0 →
        Set.BijOn g.eval (subfieldPoints (K := K) (p ^ m)) (subfieldPoints (p ^ m)) →
        ((¬ p ∣ n) ↔ ∀ c ∈ subfieldPoints (K := K) (p ^ m), c ≠ 1 →
          uniformity (fun x => u * (x ^ (p ^ m) - x) +
            g.eval (traceValue (p ^ m) n x)) c = 1)

end Audit.A3447s14
