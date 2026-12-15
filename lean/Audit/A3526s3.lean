import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s3

def kSets (m k : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 m).powerset.filter (fun A => A.card = k)

def shiftPrecedes (A B : Finset ℕ) : Prop :=
  A ≠ B ∧ List.Forall₂ (· ≤ ·) (A.sort (· ≤ ·)) (B.sort (· ≤ ·))

def IsInitial (m k : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ G ∈ kSets m k, ∀ H ∈ F, shiftPrecedes G H → G ∈ F

noncomputable def matchingNumber (F : Finset (Finset ℕ)) : ℕ :=
  sSup {n : ℕ | ∃ M : Finset (Finset ℕ),
    M ⊆ F ∧ (M : Set (Finset ℕ)).Pairwise (fun A B => Disjoint A B) ∧ M.card = n}

def claim_1 : Prop :=
  ∀ (m k : ℕ) (Ftil : Finset (Finset ℕ)), Ftil ⊆ kSets m k →
    ∃ F : Finset (Finset ℕ), F ⊆ kSets m k ∧ IsInitial m k F ∧
      F.card = Ftil.card ∧ matchingNumber F ≤ matchingNumber Ftil

end Audit.A3526s3
