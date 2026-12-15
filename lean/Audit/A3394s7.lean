import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3394s7

def differentialCount {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (d : ℕ) (a b : K) : ℕ :=
  (Finset.univ.filter (fun x => (x + a) ^ d - x ^ d = b)).card

def differentialSpectrumEntry {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (d i : ℕ) : ℕ :=
  (Finset.univ.filter (fun b => differentialCount (K := K) d 1 b = i)).card

def IsLocallyAPN {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (d : ℕ) : Prop :=
  (∀ b : K, b ≠ 0 → b ≠ 1 → b ≠ -1 → differentialCount (K := K) d 1 b ≤ 2) ∧
  (∃ b : K, b ≠ 0 ∧ b ≠ 1 ∧ b ≠ -1 ∧ differentialCount (K := K) d 1 b = 2)

def claim_1 : Prop :=
  ∀ (p m k : ℕ) (K : Type*) [Fact p.Prime] [Field K] [Fintype K] [DecidableEq K],
    p ≠ 2 → 0 < m → 0 < k → Fintype.card K = (p ^ m) ^ 2 →
    Nat.Coprime k (p ^ m + 1) →
    let q := p ^ m
    let d := k * (q - 1)
    IsLocallyAPN (K := K) d ∧
      (if q % 3 = 2 then
        (differentialSpectrumEntry (K := K) d 0 : ℤ) = ((q : ℤ) ^ 2 - 1) / 2 - ((q : ℤ) - 1) ∧
        (differentialSpectrumEntry (K := K) d 1 : ℤ) = 3 * ((q : ℤ) - 1) ∧
        (differentialSpectrumEntry (K := K) d 2 : ℤ) = ((q : ℤ) ^ 2 - 1) / 2 - 2 * (q : ℤ) ∧
        differentialSpectrumEntry (K := K) d 3 = 2 ∧
        differentialSpectrumEntry (K := K) d (q - 2) = 1
      else
        (differentialSpectrumEntry (K := K) d 0 : ℤ) = ((q : ℤ) ^ 2 - 1) / 2 - ((q : ℤ) + 1) ∧
        (differentialSpectrumEntry (K := K) d 1 : ℤ) = 3 * (q : ℤ) - 1 ∧
        (differentialSpectrumEntry (K := K) d 2 : ℤ) = ((q : ℤ) ^ 2 - 1) / 2 - 2 * ((q : ℤ) - 1) ∧
        differentialSpectrumEntry (K := K) d (q - 2) = 1)

end Audit.A3394s7
