import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3908s8

open scoped BigOperators

noncomputable def weightedAverage (N d : ℕ) (p : Fin N → ℝ) (x : Fin N → (Fin d → ℝ)) : Fin d → ℝ :=
  ∑ k : Fin N, p k • x k

noncomputable def schemeIAgg (N K d : ℕ) (v : Fin N → (Fin d → ℝ)) (draw : Fin K → Fin N) : Fin d → ℝ :=
  ((K : ℝ)⁻¹) • (∑ r : Fin K, v (draw r))

noncomputable def schemeIWeight (N K : ℕ) (p : Fin N → ℝ) (draw : Fin K → Fin N) : ℝ :=
  ∏ r : Fin K, p (draw r)

noncomputable def schemeIBarW (N K d : ℕ) (p : Fin N → ℝ) (v : Fin N → (Fin d → ℝ))
    (draw : Fin K → Fin N) : Fin d → ℝ :=
  weightedAverage N d p (fun _ : Fin N => schemeIAgg N K d v draw)

noncomputable def schemeIExpected (N K d : ℕ) (p : Fin N → ℝ) (v : Fin N → (Fin d → ℝ)) : Fin d → ℝ :=
  ∑ draw : (Fin K → Fin N),
    schemeIWeight N K p draw • schemeIBarW N K d p v draw

noncomputable def schemeIIAgg (N K d : ℕ) (p : Fin N → ℝ) (v : Fin N → (Fin d → ℝ))
    (S : Finset (Fin N)) : Fin d → ℝ :=
  ((N : ℝ) / (K : ℝ)) • (∑ k ∈ S, p k • v k)

noncomputable def schemeIIBarW (N K d : ℕ) (p : Fin N → ℝ) (v : Fin N → (Fin d → ℝ))
    (S : Finset (Fin N)) : Fin d → ℝ :=
  weightedAverage N d p (fun _ : Fin N => schemeIIAgg N K d p v S)

abbrev KSubsets (N K : ℕ) : Type :=
  {T : Finset (Fin N) // T.card = K}

noncomputable def schemeIIExpected (N K d : ℕ) (p : Fin N → ℝ) (v : Fin N → (Fin d → ℝ)) : Fin d → ℝ :=
  ((Nat.choose N K : ℝ)⁻¹) •
    (∑ S : KSubsets N K, schemeIIBarW N K d p v S.1)

def IsSyncStep (E m : ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ m = n * E

def claim_1 : Prop :=
  ∀ (N K E t d : ℕ),
    1 ≤ K →
    K < N →
    1 ≤ E →
    IsSyncStep E (t + 1) →
    ∀ (p : Fin N → ℝ) (vNext : Fin N → (Fin d → ℝ)),
      (∀ k : Fin N, 0 ≤ p k) →
      (∑ k : Fin N, p k) = 1 →
      (schemeIExpected N K d p vNext = weightedAverage N d p vNext) ∧
      ((∀ k : Fin N, p k = (N : ℝ)⁻¹) →
        schemeIIExpected N K d p vNext = weightedAverage N d p vNext)

end Audit.A3908s8
