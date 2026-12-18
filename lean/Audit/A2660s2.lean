import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2660s2

open Finset Filter Topology

def uniform {n : ℕ} (k : ℕ) (H : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ H, A.card = k

def degree {n : ℕ} (H : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℕ :=
  (H.filter fun A => S ⊆ A).card

noncomputable def minimumDegree {n : ℕ} (H : Finset (Finset (Fin n))) (d : ℕ) : ℕ :=
  sInf {j : ℕ | ∃ S : Finset (Fin n), S.card = d ∧ degree H S = j}

def fractionalWeights {n : ℕ} (H : Finset (Finset (Fin n))) (w : Finset (Fin n) → ℝ) : Prop :=
  (∀ A ∈ H, 0 ≤ w A ∧ w A ≤ 1) ∧
  (∀ v : Fin n, ∑ A ∈ H.filter (fun A => v ∈ A), w A ≤ 1)

noncomputable def fractionalNumber {n : ℕ} (H : Finset (Finset (Fin n))) : ℝ :=
  sSup ((fun w : Finset (Fin n) → ℝ => ∑ A ∈ H, w A) '' {w | fractionalWeights H w})

noncomputable def threshold (n k d : ℕ) : ℕ :=
  sInf {b : ℕ | ∀ H : Finset (Finset (Fin n)), uniform k H →
    b ≤ minimumDegree H d → (n : ℝ)/k ≤ fractionalNumber H}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ k d : ℕ, (3 ≤ k ∧ (k : ℤ)-4 ≤ (d : ℤ) ∧ d ≤ k-1) →
    Tendsto (fun n : ℕ => (threshold n k d : ℝ) /
      ((1-(((k : ℝ)-1)/k)^(k-d)) * (Nat.choose (n-d) (k-d) : ℝ))) atTop (nhds 1)

end Audit.A2660s2
