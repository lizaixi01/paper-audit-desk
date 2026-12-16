import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3075s2

def IsQsPoly (q s n : ℕ) (K : Type) [Field K] (f : K → K) : Prop :=
  ∃ a : ℕ → K, ∀ x : K, f x = ∑ i ∈ Finset.range n, a i * x ^ ((q ^ s) ^ i)

def IsQPolyFn (q n : ℕ) (K : Type) [Field K] (f : K → K) : Prop :=
  ∃ a : ℕ → K, (∀ i : ℕ, i < n → (a i) ^ (q ^ n) = a i) ∧
    ∀ x : K, f x = ∑ i ∈ Finset.range n, a i * x ^ (q ^ i)

def ClosedAdd (K : Type) [Field K] (C : Set (K → K)) : Prop :=
  ∀ f : K → K, f ∈ C → ∀ g : K → K, g ∈ C → f + g ∈ C

def ClosedSubfieldScalar (t q : ℕ) (K : Type) [Field K] (C : Set (K → K)) : Prop :=
  ∀ c : K, c ^ (q ^ t) = c → ∀ f : K → K, f ∈ C → c • f ∈ C

def IsMRDQs (q s n : ℕ) (K : Type) [Field K] (C : Set (K → K)) : Prop :=
  ∃ kk : ℕ, Nat.card C = (q ^ s) ^ (n * kk) ∧
    ∀ f : K → K, f ∈ C → f ≠ 0 →
      Nat.card { x : K // f x = 0 } ≤ (q ^ s) ^ (kk - 1)

def IsMRDQ (q n : ℕ) (K : Type) [Field K] (C : Set (K → K)) : Prop :=
  ∃ kk : ℕ, Nat.card C = q ^ (n * kk) ∧ ClosedAdd K C ∧
    ClosedSubfieldScalar 1 q K C ∧
    ∀ f : K → K, f ∈ C → f ≠ 0 →
      Nat.card { x : { y : K // y ^ (q ^ n) = y } // f x.1 = 0 } ≤ q ^ (kk - 1)

def claim_1 : Prop :=
  ∀ (q s n k p e : ℕ), Nat.Prime p → 0 < e → q = p ^ e →
    0 < s → 0 < n → Nat.gcd n s = 1 → k < n →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Nat.card K = q ^ (s * n) →
      ∀ (M : Submodule K (K → K)), Module.finrank K M = k →
        (∀ f : K → K, f ∈ M → IsQsPoly q s n K f) →
        ClosedSubfieldScalar s q K (M : Set (K → K)) →
        IsMRDQs q s n K (M : Set (K → K)) →
        let T : Set (K → K) := { f : K → K | f ∈ M ∧ IsQPolyFn q n K f }
        (IsMRDQ q n K T ↔ Nat.card T = q ^ (n * k))

end Audit.A3075s2
