import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3748s51

universe u

variable {F : Type u} [Field F]

structure PointCode (F : Type u) [Field F] (n k : ℕ) where
  points : Fin n → (Fin k → F)

def PointCode.fullRank {n k : ℕ} (C : PointCode F n k) (S : Finset (Fin n)) : Prop :=
  Module.finrank F (Submodule.span F (C.points '' (S : Set (Fin n)))) = k

def PointCode.hasDistance {n k : ℕ} (C : PointCode F n k) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n),
    Module.finrank F (Submodule.span F (C.points '' (S : Set (Fin n)))) ≤ k - 1 →
      S.card ≤ n - d

def PointCode.hasInformationLocality {n k : ℕ} (C : PointCode F n k) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n), C.fullRank I ∧
    ∀ i ∈ I, ∃ R : Finset (Fin n),
      R.card ≤ r ∧ C.points i ∈ Submodule.span F (C.points '' (R : Set (Fin n)))

def PointCode.localityIs {n k : ℕ} (C : PointCode F n k) (i : Fin n) (r : ℕ) : Prop :=
  (∃ R : Finset (Fin n),
    R.card = r ∧ C.points i ∈ Submodule.span F (C.points '' (R : Set (Fin n)))) ∧
  ∀ s : ℕ, (∃ R : Finset (Fin n),
    R.card = s ∧ C.points i ∈ Submodule.span F (C.points '' (R : Set (Fin n)))) → r ≤ s

def PointCode.localityGreater {n k : ℕ} (C : PointCode F n k) (i : Fin n) (r : ℕ) : Prop :=
  ∀ s : ℕ, (∃ R : Finset (Fin n),
    R.card = s ∧ C.points i ∈ Submodule.span F (C.points '' (R : Set (Fin n)))) → r < s

def PointCode.isSystematic {n k : ℕ} (C : PointCode F n k) : Prop :=
  ∃ I : Finset (Fin n), C.fullRank I ∧ I.card = k

def PointCode.isOptimal {n k : ℕ} (C : PointCode F n k) (r d : ℕ) : Prop :=
  C.isSystematic ∧ C.hasInformationLocality r ∧ C.hasDistance d ∧
    n = k + k / r + d - 2

def Separated {n : ℕ} (I J : Finset (Fin n)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, i ≠ j

def claim_1 : Prop :=
  ∀ (n k r d : ℕ) (F : Type u) [Field F] (C : PointCode F n k),
    0 < r → r < k → r ∣ k → d < r + 3 →
    C.isOptimal r d →
    ∃ I Cp Cpp : Finset (Fin n),
      Separated I Cp ∧ Separated I Cpp ∧ Separated Cp Cpp ∧
      I ∪ Cp ∪ Cpp = Finset.univ ∧
      (∀ i ∈ I ∪ Cp, C.localityIs i r) ∧
      (∀ i ∈ Cpp, C.localityGreater i r)

end Audit.A3748s51
