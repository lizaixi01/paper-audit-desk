import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s19

open Finset
open scoped BigOperators

def subsets (n k : ℕ) : Finset (Finset ℕ) := (Icc 1 n).powersetCard k
def fractional (n : ℕ) (H : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) : Prop :=
  (∀ E∈H, 0≤w E ∧ w E≤1) ∧ (∀ E, E∉H → w E=0) ∧
  ∀ v∈Icc 1 n, (∑ E ∈ H.filter (fun E => v∈E),w E)≤1
noncomputable def fractionalValue (n : ℕ) (H : Finset (Finset ℕ)) : ℝ :=
  sSup {t | ∃ w, fractional n H w ∧ t=∑ E ∈ H,w E}
noncomputable def minDegree (n d : ℕ) (H : Finset (Finset ℕ)) : ℕ :=
  if h : (subsets n d).Nonempty then (subsets n d).inf' h (fun S => (H.filter (fun E => S ⊆ E)).card) else 0
noncomputable def threshold (n k s d : ℕ) : ℕ := by
  classical
  exact ((subsets n k).powerset.filter (fun H => fractionalValue n H < (s:ℝ)+1)).sup (minDegree n d)
def claim_1 : Prop := ∃ s₀ : ℕ, ∀ n k s d : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ s → s₀ ≤ s → 1 ≤ d → d ≤ k - 1 →
  (s:ℝ) ≤ (n:ℝ)/(k:ℝ) → 5/3*((k:ℝ)-(d:ℝ))*(s:ℝ)-2/3*(s:ℝ) ≤ (n:ℝ)-(d:ℝ) →
  threshold n k s d = (n-d).choose (k-d) - (n-s-d).choose (k-d)

end Audit.A3526s19
