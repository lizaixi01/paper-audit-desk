import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s11

def hypercubeAdj (n : ℕ) (x y : Fin n → Bool) : Prop :=
  ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

def IsDominating (n : ℕ) (S : Finset (Fin n → Bool)) : Prop :=
  ∀ v, v ∉ S → ∃ u ∈ S, hypercubeAdj n u v

def IsTotalDominating (n : ℕ) (S : Finset (Fin n → Bool)) : Prop :=
  ∀ v, ∃ u ∈ S, hypercubeAdj n u v

def IsPairedDominating (n : ℕ) (S : Finset (Fin n → Bool)) : Prop :=
  IsTotalDominating n S ∧
    ∃ f : (Fin n → Bool) → (Fin n → Bool),
      (∀ v ∈ S, f v ∈ S) ∧
      (∀ v ∈ S, f v ≠ v) ∧
      (∀ v ∈ S, f (f v) = v) ∧
      (∀ v ∈ S, hypercubeAdj n v (f v))

def IsTotalRestrainedDominating (n : ℕ) (S : Finset (Fin n → Bool)) : Prop :=
  IsTotalDominating n S ∧
    ∀ v, v ∉ S → ∃ u, u ∉ S ∧ hypercubeAdj n u v

noncomputable def dominationNumber (n : ℕ) : ℕ :=
  sInf {k | ∃ S : Finset (Fin n → Bool), IsDominating n S ∧ S.card = k}

noncomputable def totalDominationNumber (n : ℕ) : ℕ :=
  sInf {k | ∃ S : Finset (Fin n → Bool), IsTotalDominating n S ∧ S.card = k}

noncomputable def pairedDominationNumber (n : ℕ) : ℕ :=
  sInf {k | ∃ S : Finset (Fin n → Bool), IsPairedDominating n S ∧ S.card = k}

noncomputable def totalRestrainedDominationNumber (n : ℕ) : ℕ :=
  sInf {k | ∃ S : Finset (Fin n → Bool), IsTotalRestrainedDominating n S ∧ S.card = k}

def claim_1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    totalDominationNumber n = pairedDominationNumber n ∧
    pairedDominationNumber n = totalRestrainedDominationNumber n

end Audit.A3461s11
