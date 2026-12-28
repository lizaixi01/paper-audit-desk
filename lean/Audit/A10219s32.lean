import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s32

def canonicalBasisVector (n : ℕ) (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then 1 else 0

def firstIndex (n : ℕ) (hn : 0 < n) : Fin n :=
  ⟨0, hn⟩

def lastIndex (n : ℕ) (hn : 0 < n) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩

def cornerMatrix (n : ℕ) (hn : 0 < n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    canonicalBasisVector n (firstIndex n hn) i *
    canonicalBasisVector n (lastIndex n hn) j

def numberOfEntries (n : ℕ) : ℕ :=
  n ^ 2

def totalSampleSets (n m : ℕ) : ℕ :=
  Nat.choose (numberOfEntries n) m

def zeroOnlySampleSets (n m : ℕ) : ℕ :=
  Nat.choose (numberOfEntries n - 1) m

def uniformZeroProbability (n m : ℕ) : ℚ :=
  (zeroOnlySampleSets n m : ℚ) / (totalSampleSets n m : ℚ)

def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n),
    cornerMatrix n hn (firstIndex n hn) (lastIndex n hn) = 1 ∧
      (∀ (i j : Fin n),
        (i ≠ firstIndex n hn ∨ j ≠ lastIndex n hn) →
          cornerMatrix n hn i j = 0) ∧
      (∀ (m : ℕ), 10 * m = 9 * numberOfEntries n →
        uniformZeroProbability n m = (1 : ℚ) / 10)

end Audit.A10219s32
