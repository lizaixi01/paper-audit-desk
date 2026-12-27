import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3304s7

def groundSet (n : ℕ) : Finset ℕ :=
  Finset.Icc 1 n

def mSubsets (n m : ℕ) : Finset (Finset ℕ) :=
  (groundSet n).powersetCard m

noncomputable def eventSet (ε : ℝ) (r n m : ℕ) (T : Finset (Finset ℕ)) :
    Finset (Finset ℕ) := by
  classical
  exact (mSubsets n m).filter (fun X =>
    ε * (Nat.choose m r : ℝ) < (((X.powersetCard r) ∩ T).card : ℝ))

noncomputable def uniformProbability (n m : ℕ) (E : Finset (Finset ℕ)) : ℝ :=
  (E.card : ℝ) / ((mSubsets n m).card : ℝ)

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ r : ℕ,
      ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ∃ m0 : ℕ,
        ∀ n m : ℕ, m0 ≤ m → m ≤ n →
          ∀ T : Finset (Finset ℕ),
            T ⊆ mSubsets n r →
            (T.card : ℝ) ≤ η * (Nat.choose n r : ℝ) →
            uniformProbability n m (eventSet ε r n m T)
              ≤ Real.exp (-(c * (m : ℝ)))

end Audit.A3304s7
