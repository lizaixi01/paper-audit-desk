import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4123s17

def kSubsets (n k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powersetCard k

def isCrossQIntersecting {t : ℕ} (q : ℕ) (F : Fin t → Finset (Finset ℕ)) : Prop :=
  ∀ i j : Fin t, i ≠ j → ∀ A ∈ F i, ∀ B ∈ F j, q ≤ (A ∩ B).card

def claim_1 : Prop :=
  ∀ (n k q t : ℕ), 1 ≤ q → q < k → 2 * k - q < n → 2 ≤ t →
    ∀ (F : Fin t → Finset (Finset ℕ)),
      (∀ i : Fin t, F i ⊆ kSubsets n k) →
      (∀ i : Fin t, (F i).Nonempty) →
      isCrossQIntersecting q F →
      (∑ i : Fin t, (F i).card) ≤
        max (n.choose k - (∑ i ∈ Finset.range q, k.choose i * (n - k).choose (k - i)) + t - 1)
            (t * (n - q).choose (k - q))

end Audit.A4123s17
