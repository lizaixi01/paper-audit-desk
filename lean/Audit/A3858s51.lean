import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3858s51

def RepAt {K : Type*} [Field K] {n k : ℕ} (c : Fin n → (Fin k → K)) (i : Fin n) (r : ℕ) : Prop :=
  ∃ R : Finset (Fin n), R.card = r ∧ i ∉ R ∧ ∃ lam : Fin n → K,
    c i = ∑ j ∈ R, lam j • c j

def LocEq {K : Type*} [Field K] {n k : ℕ} (c : Fin n → (Fin k → K)) (i : Fin n) (r : ℕ) : Prop :=
  RepAt c i r ∧ ∀ m : ℕ, m < r → ¬ RepAt c i m

def LocGt {K : Type*} [Field K] {n k : ℕ} (c : Fin n → (Fin k → K)) (i : Fin n) (r : ℕ) : Prop :=
  (∃ m : ℕ, r < m ∧ RepAt c i m) ∧ ∀ m : ℕ, m ≤ r → ¬ RepAt c i m

def LocLe {K : Type*} [Field K] [Fintype K] {n k : ℕ} (c : Fin n → (Fin k → K)) (i : Fin n) (r : ℕ) : Prop :=
  ∃ m ≤ r, RepAt c i m

def HasDistance {K : Type*} [Field K] {n k : ℕ} (d : ℕ) (c : Fin n → (Fin k → K)) : Prop :=
  ∀ S : Finset (Fin n),
    Module.finrank K (Submodule.span K ((fun i => c i) '' (S : Set (Fin n)))) ≤ k - 1 →
    S.card ≤ n - d

def HasInformationLocality {K : Type*} [Field K] [Fintype K] {n k : ℕ} (r : ℕ) (c : Fin n → (Fin k → K)) : Prop :=
  ∃ I : Finset (Fin n),
    Submodule.span K ((fun i => c i) '' (I : Set (Fin n))) = ⊤ ∧
    ∀ i ∈ I, LocLe c i r

def IsSystematic {K : Type*} [Field K] {n k : ℕ} (c : Fin n → (Fin k → K)) : Prop :=
  ∃ σ : Fin k → Fin n, Function.Injective σ ∧
    ∀ t : Fin k, c (σ t) = Pi.single t (1 : K)

def claim_1 : Prop :=
  ∀ {K : Type*} [Field K] [Fintype K] {n k r d : ℕ}
    (c : Fin n → (Fin k → K)),
    0 < r → r < k → r ∣ k → r < d + 3 →
    n = k + k / r + d - 2 →
    HasDistance d c →
    HasInformationLocality r c →
    IsSystematic c →
    ∃ I C' C'' : Finset (Fin n),
      Disjoint I C' ∧ Disjoint I C'' ∧ Disjoint C' C'' ∧
      I ∪ C' ∪ C'' = Finset.univ ∧
      (∀ i ∈ I ∪ C', LocEq c i r) ∧
      (∀ i ∈ C'', LocGt c i r)

end Audit.A3858s51
