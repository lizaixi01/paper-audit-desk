import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3680s51

def Recoverable {n k : ℕ} {F : Type*} [Field F] (C : Fin n → Fin k → F) (i : Fin n) (s : ℕ) : Prop :=
  ∃ R : Finset (Fin n), R.card = s ∧ ∃ lam : Fin n → F, C i = ∑ j ∈ R, lam j • C j

def LocEq {n k : ℕ} {F : Type*} [Field F] (C : Fin n → Fin k → F) (i : Fin n) (r : ℕ) : Prop :=
  Recoverable C i r ∧ ∀ s : ℕ, s < r → ¬ Recoverable C i s

def LocGt {n k : ℕ} {F : Type*} [Field F] (C : Fin n → Fin k → F) (i : Fin n) (r : ℕ) : Prop :=
  ∀ s : ℕ, s ≤ r → ¬ Recoverable C i s

def InfoLocality {n k : ℕ} {F : Type*} [Field F] (C : Fin n → Fin k → F) (r : ℕ) : Prop :=
  ∃ I : Set (Fin n), Submodule.span F (C '' I) = ⊤ ∧ ∀ i : Fin n, i ∈ I → ∃ s : ℕ, s ≤ r ∧ Recoverable C i s

def HasDistance {n k : ℕ} {F : Type*} [Field F] (C : Fin n → Fin k → F) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), Module.finrank F (Submodule.span F (C '' (S : Set (Fin n)))) ≤ k - 1 → S.card ≤ n - d

def claim_1 : Prop :=
  ∀ (n k d r : ℕ) {F : Type*} [Field F] [Fintype F] (C : Fin n → Fin k → F),
    r < d + 3 →
    r ∣ k →
    r < k →
    n = k + k / r + (d - 2) →
    Submodule.span F (Set.range C) = ⊤ →
    HasDistance C d →
    InfoLocality C r →
    ∃ I Cprime Cdoubleprime : Set (Fin n),
      Disjoint I Cprime ∧
      Disjoint I Cdoubleprime ∧
      Disjoint Cprime Cdoubleprime ∧
      I ∪ Cprime ∪ Cdoubleprime = Set.univ ∧
      (∀ i : Fin n, i ∈ I ∪ Cprime → LocEq C i r) ∧
      (∀ i : Fin n, i ∈ Cdoubleprime → LocGt C i r)

end Audit.A3680s51
