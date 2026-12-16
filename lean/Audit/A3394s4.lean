import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s4

def deltaF (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) (a b : K) : ℕ :=
  (Finset.univ.filter (fun x : K => (x + a) ^ d - x ^ d = b)).card

def cntDS (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b : K => deltaF K d 1 b = i)).card

def claim_1 : Prop :=
  ∀ (m k : ℕ), 0 < m → 0 < k → Nat.gcd k (2 ^ m + 1) = 1 →
    ∀ (K : Type) (_ : Field K) (_ : Fintype K), CharP K 2 →
      Fintype.card K = 2 ^ (2 * m) →
      let d : ℕ := k * (2 ^ m - 1)
      -- locally-APN: max { δ_F(1,b) : b ∈ F_{q^2} \ F_2 } = 2
      ((∀ b : K, b ≠ 0 → b ≠ 1 → @deltaF K _ _ (Classical.decEq K) d 1 b ≤ 2) ∧
        ∃ b : K, b ≠ 0 ∧ b ≠ 1 ∧ @deltaF K _ _ (Classical.decEq K) d 1 b = 2) ∧
      (Even m →
        @cntDS K _ _ (Classical.decEq K) d 0 = 2 ^ (2 * m - 1) + 2 ^ (m - 1) - 2 ∧
        @cntDS K _ _ (Classical.decEq K) d 2 = 2 ^ (2 * m - 1) - 2 ^ (m - 1) + 1 ∧
        @cntDS K _ _ (Classical.decEq K) d (2 ^ m - 2) = 1 ∧
        (∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 2 ^ m - 2 → @cntDS K _ _ (Classical.decEq K) d i = 0)) ∧
      (Odd m →
        @cntDS K _ _ (Classical.decEq K) d 0 = 2 ^ (2 * m - 1) + 2 ^ (m - 1) - 1 ∧
        @cntDS K _ _ (Classical.decEq K) d 2 = 2 ^ (2 * m - 1) - 2 ^ (m - 1) - 1 ∧
        @cntDS K _ _ (Classical.decEq K) d 4 = 1 ∧
        @cntDS K _ _ (Classical.decEq K) d (2 ^ m - 2) = 1 ∧
        (∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 → i ≠ 2 ^ m - 2 → @cntDS K _ _ (Classical.decEq K) d i = 0))

end Audit.A3394s4
