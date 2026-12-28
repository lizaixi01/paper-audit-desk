import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3728s32

open scoped BigOperators

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev KSubset (N K : ℕ) := {S : Finset (Fin N) // S.card = K}

noncomputable def globalObj (N d : ℕ) (p : Fin N → ℝ) (F : Fin N → Vec d → ℝ)
    (w : Vec d) : ℝ :=
  ∑ k : Fin N, p k * F k w

noncomputable def weightedAvg (N d : ℕ) (p : Fin N → ℝ) (w : Fin N → Vec d) : Vec d :=
  ∑ k : Fin N, p k • w k

noncomputable def subsetAvg (N K d : ℕ) (w : Fin N → Vec d) (S : KSubset N K) : Vec d :=
  (1 / (K : ℝ)) • ∑ k ∈ S.1, w k

noncomputable def setExpect (N K : ℕ) (q : KSubset N K → ℝ)
    (g : KSubset N K → ℝ) : ℝ :=
  ∑ S : KSubset N K, q S * g S

noncomputable def qt (N K d : ℕ) (p : Fin N → ℝ) (q : KSubset N K → ℝ)
    (L0 : KSubset N K → ℝ) (wloc : Fin N → Vec d) : ℝ :=
  setExpect N K q
    (fun S => L0 S * ‖subsetAvg N K d wloc S - weightedAvg N d p wloc‖)

def claim_1 : Prop :=
  ∀ (N K d : ℕ), 0 < N → 0 < K → K ≤ N →
  ∀ (p : Fin N → ℝ) (F : Fin N → Vec d → ℝ)
    (q : KSubset N K → ℝ) (L0 : KSubset N K → ℝ)
    (wloc : Fin N → Vec d),
    (∀ k : Fin N, 0 ≤ p k) →
    (∑ k : Fin N, p k = 1) →
    (∀ S : KSubset N K, 0 ≤ q S) →
    (∑ S : KSubset N K, q S = 1) →
    (∀ S : KSubset N K, 0 ≤ L0 S) →
    (∀ S : KSubset N K, 0 < q S →
      globalObj N d p F (subsetAvg N K d wloc S) ≤
        globalObj N d p F (weightedAvg N d p wloc) +
          L0 S * ‖subsetAvg N K d wloc S - weightedAvg N d p wloc‖) →
    setExpect N K q
        (fun S => globalObj N d p F (subsetAvg N K d wloc S)) ≤
      globalObj N d p F (weightedAvg N d p wloc) +
        qt N K d p q L0 wloc

end Audit.A3728s32
