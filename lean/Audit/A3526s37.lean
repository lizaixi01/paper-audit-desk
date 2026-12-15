import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s37

open Classical in
noncomputable def matchingNumber (F : Finset (Finset ℕ)) : ℕ :=
  (F.powerset.filter
    (fun G : Finset (Finset ℕ) => (↑G : Set (Finset ℕ)).PairwiseDisjoint id)).sup Finset.card

def claim_1 : Prop :=
  ∀ (n k s q : ℕ) (A : ℕ → Finset ℕ) (F : Finset (Finset ℕ)),
    0 < n → 0 < k → 0 < s → k * (s + 1) ≤ n →
    s < q → n = q * k →
    (∀ i ∈ Finset.Icc 1 q, (A i).card = k) →
    ((Finset.Icc 1 q : Set ℕ)).PairwiseDisjoint A →
    (Finset.Icc 1 q).biUnion A = Finset.Icc 1 n →
    (∀ f ∈ F, f ⊆ Finset.Icc 1 n ∧ f.card = k) →
    matchingNumber F ≤ s →
    (F ∩ (Finset.Icc 1 q).image A).card ≤ s

end Audit.A3526s37
