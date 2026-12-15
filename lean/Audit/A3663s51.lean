import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3663s51

noncomputable def weightOf (n k : Nat) (K : Type) [Field K] (pt : Fin n → Fin k → K) (x : Fin k → K) : Nat :=
  { i | ∑ j, pt i j * x j ≠ 0 }.ncard

def HasDistance (n k d : Nat) (K : Type) [Field K] (pt : Fin n → Fin k → K) : Prop :=
  (∀ x : Fin k → K, x ≠ 0 → d ≤ weightOf n k K pt x) ∧
  ∃ x : Fin k → K, x ≠ 0 ∧ weightOf n k K pt x = d

def recoveryExists (n k r : Nat) (K : Type) [Field K] (pt : Fin n → Fin k → K) (i : Fin n) : Prop :=
  ∃ R : Finset (Fin n), i ∉ R ∧ R.card = r ∧
    pt i ∈ Submodule.span K (pt '' (R : Set (Fin n)))

def locEq (n k r : Nat) (K : Type) [Field K] (pt : Fin n → Fin k → K) (i : Fin n) : Prop :=
  recoveryExists n k r K pt i ∧ ∀ s : Nat, s < r → ¬ recoveryExists n k s K pt i

def locGt (n k r : Nat) (K : Type) [Field K] (pt : Fin n → Fin k → K) (i : Fin n) : Prop :=
  ∃ s : Nat, r < s ∧ recoveryExists n k s K pt i ∧
    ∀ t : Nat, t < s → ¬ recoveryExists n k t K pt i

def hasInformationLocality (n k r : Nat) (K : Type) [Field K] (pt : Fin n → Fin k → K) : Prop :=
  ∃ I : Finset (Fin n),
    Submodule.span K (pt '' (I : Set (Fin n))) = ⊤ ∧
    ∀ i ∈ I, ∃ s : Nat, s ≤ r ∧ recoveryExists n k s K pt i

def isOptimal (n k d r : Nat) : Prop :=
  (n : Int) - (k : Int) =
    (Nat.ceil ((k : Rat) / (r : Rat)) : Int) + (d : Int) - 2

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (n k d r : Nat) (pt : Fin n → Fin k → K),
    r < d + 3 →
    r < k →
    r ∣ k →
    HasDistance n k d K pt →
    hasInformationLocality n k r K pt →
    isOptimal n k d r →
    ∃ I Cp Cpp : Finset (Fin n),
      Disjoint I Cp ∧ Disjoint I Cpp ∧ Disjoint Cp Cpp ∧
      I ∪ Cp ∪ Cpp = Finset.univ ∧
      I.card = k ∧
      Submodule.span K (pt '' (I : Set (Fin n))) = ⊤ ∧
      (∀ i ∈ I ∪ Cp, locEq n k r K pt i) ∧
      (∀ i ∈ Cpp, locGt n k r K pt i)

end Audit.A3663s51
