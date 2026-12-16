import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s26

def IsMatching (M : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B

noncomputable instance decidableIsMatching : DecidablePred IsMatching :=
  fun _ => Classical.propDecidable _

noncomputable def matchingNumber (F : Finset (Finset ℕ)) : ℕ :=
  (F.powerset.filter IsMatching).sup Finset.card

noncomputable def mFun (n k s : ℕ) : ℕ :=
  (((Finset.Icc 1 n).powersetCard k).powerset.filter
    (fun F => matchingNumber F < s + 1)).sup Finset.card

def claim_1 : Prop :=
  ∀ n k s : ℕ, 0 < n ∧ 0 < k ∧ 0 < s ∧ k * (s + 1) ≤ n →
    mFun n k s ≤ s * Nat.choose (n - 1) (k - 1)

end Audit.A3526s26
