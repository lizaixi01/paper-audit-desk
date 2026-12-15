import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s51

def Recoverable {F : Type} [Field F] {k n : ℕ} (c : Fin n → (Fin k → F)) (i : Fin n) (m : ℕ) : Prop :=
  ∃ (S : Finset (Fin n)) (lam : Fin n → F),
    S.card = m ∧ (∀ j : Fin n, j ∉ S → lam j = 0) ∧ c i = ∑ j : Fin n, lam j • c j

def HasLocLe {F : Type} [Field F] {k n : ℕ} (c : Fin n → (Fin k → F)) (i : Fin n) (r : ℕ) : Prop :=
  ∃ m : ℕ, m ≤ r ∧ Recoverable c i m

def LocEq {F : Type} [Field F] {k n : ℕ} (c : Fin n → (Fin k → F)) (i : Fin n) (r : ℕ) : Prop :=
  Recoverable c i r ∧ ∀ m : ℕ, m < r → ¬ Recoverable c i m

def LocGt {F : Type} [Field F] {k n : ℕ} (c : Fin n → (Fin k → F)) (i : Fin n) (r : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ r → ¬ Recoverable c i m

def DistanceCondition {F : Type} [Field F] {k n d : ℕ} (c : Fin n → (Fin k → F)) : Prop :=
  ∀ S : Finset (Fin n),
    Module.finrank F (Submodule.span F ((fun j : Fin n => c j) '' (S : Set (Fin n)))) < k →
    S.card + d ≤ n

def Systematic {F : Type} [Field F] {k n : ℕ} (c : Fin n → (Fin k → F)) : Prop :=
  ∃ e : Fin k → Fin n, Function.Injective e ∧ ∀ i : Fin k, c (e i) = Pi.single i 1

def InformationLocality {F : Type} [Field F] {k n r : ℕ} (c : Fin n → (Fin k → F)) : Prop :=
  ∃ I : Finset (Fin n),
    Submodule.span F ((fun j : Fin n => c j) '' (I : Set (Fin n))) = ⊤ ∧
    ∀ i : Fin n, i ∈ I → HasLocLe c i r

def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n k r d : ℕ) (c : Fin n → (Fin k → F)),
    r < k →
    r ∣ k →
    r < d + 3 →
    n = k + k / r + d - 2 →
    Submodule.span F (Set.range c) = ⊤ →
    DistanceCondition (d := d) c →
    Systematic c →
    InformationLocality (r := r) c →
    ∃ I Cp Cpp : Finset (Fin n),
      Disjoint I Cp ∧
      Disjoint I Cpp ∧
      Disjoint Cp Cpp ∧
      I ∪ Cp ∪ Cpp = Finset.univ ∧
      (∀ i : Fin n, i ∈ I ∪ Cp → LocEq c i r) ∧
      (∀ i : Fin n, i ∈ Cpp → LocGt c i r)

end Audit.A3806s51
