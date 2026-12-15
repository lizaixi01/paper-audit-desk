import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s51

def LocExists {F : Type*} [Field F] {n k : ℕ} (c : Fin n → Fin k → F) (i : Fin n) (r : ℕ) : Prop :=
  ∃ R : Finset (Fin n), R.card = r ∧ ∃ lam : Fin n → F, c i = ∑ j ∈ R, lam j • c j

def LocEq {F : Type*} [Field F] {n k : ℕ} (c : Fin n → Fin k → F) (i : Fin n) (r : ℕ) : Prop :=
  LocExists c i r ∧ ∀ m : ℕ, LocExists c i m → r ≤ m

def HasInfoLocality (F : Type*) [Field F] (n k r : ℕ) (c : Fin n → Fin k → F) : Prop :=
  ∃ I : Finset (Fin n), Submodule.span F (c '' ↑I) = ⊤ ∧ ∀ i ∈ I, ∃ m : ℕ, m ≤ r ∧ LocEq c i m

def HasDistAtMost (F : Type*) [Field F] (n k d : ℕ) (c : Fin n → Fin k → F) : Prop :=
  ∀ S : Finset (Fin n), (Module.finrank F (Submodule.span F (c '' ↑S)) : ℤ) ≤ (k : ℤ) - 1 → (S.card : ℤ) ≤ (n : ℤ) - (d : ℤ)

def HasExactDistance (F : Type*) [Field F] (n k d : ℕ) (c : Fin n → Fin k → F) : Prop :=
  HasDistAtMost F n k d c ∧ ¬ HasDistAtMost F n k (d + 1) c

def IsOptimalRDCode (F : Type*) [Field F] (n k d r : ℕ) (c : Fin n → Fin k → F) : Prop :=
  HasInfoLocality F n k r c ∧ HasExactDistance F n k d c ∧ (n : ℤ) - (k : ℤ) = (Nat.ceil ((k : ℚ) / (r : ℚ)) : ℤ) + (d : ℤ) - 2

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] (n k d r : ℕ) (c : Fin n → Fin k → F),
    0 < r → r < d + 3 → r ∣ k → IsOptimalRDCode F n k d r c →
    ∃ I P Q : Finset (Fin n),
      Disjoint I P ∧ Disjoint I Q ∧ Disjoint P Q ∧ I ∪ P ∪ Q = Finset.univ ∧
      (∀ i ∈ I ∪ P, LocEq c i r) ∧
      (∀ i ∈ Q, ∃ m : ℕ, LocEq c i m ∧ r < m)

end Audit.A3806s51
