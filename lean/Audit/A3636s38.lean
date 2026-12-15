import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s38

def SpectrumEnergy (s : Multiset ℤ) : ℤ :=
  (s.map (fun x => if x < 0 then -x else x)).sum

def claim_1 : Prop :=
  ∀ (n k : ℤ), 3 ≤ n → 0 < k →
  ∀ (base : Multiset ℤ) (negLine negLineLap posLine posLineLap : Multiset ℤ)
    (negEnergy negLapEnergy negSignlessEnergy : ℤ)
    (baseEnergy baseLapEnergy baseSignlessEnergy : ℤ),
    base = Multiset.replicate (n - 1).toNat 0 + {k} →
    k = n - 1 →
    negLine = {-2 * (n - 2)} +
      Multiset.replicate (n - 1).toNat (-(n - 3)) +
      Multiset.replicate ((n - 1) * (n - 2) / 2 - 1).toNat 2 →
    negLineLap = {4 * n - 8} +
      Multiset.replicate (n - 1).toNat (3 * n - 7) +
      Multiset.replicate ((n - 1) * (n - 2) / 2 - 1).toNat (2 * n - 6) →
    posLine = {2 * (n - 2)} +
      Multiset.replicate (n - 1).toNat (n - 3) +
      Multiset.replicate ((n - 1) * (n - 2) / 2 - 1).toNat (-2) →
    posLineLap = {2} +
      Multiset.replicate (n - 1).toNat (n + 1) +
      Multiset.replicate ((n - 1) * (n - 2) / 2 - 1).toNat (2 * n) →
    negEnergy = (n - 1) * (2 * n - 5) + 2 * (n - 3) →
    negLapEnergy = negEnergy →
    SpectrumEnergy negLine = negEnergy →
    posLine = negLine.map (fun x => -x) →
    baseEnergy = negEnergy →
    baseLapEnergy = negEnergy →
    baseSignlessEnergy = negEnergy

end Audit.A3636s38
