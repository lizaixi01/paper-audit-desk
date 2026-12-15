import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3759s51

def Recovers {n k : Nat} {F : Type*} [Field F] (c : Fin n → Fin k → F) (i : Fin n) (S : Finset (Fin n)) : Prop :=
  i ∉ S ∧ ∃ lam : Fin n → F, c i = ∑ j ∈ S, lam j • c j

def LocEq {n k r : Nat} {F : Type*} [Field F] (c : Fin n → Fin k → F) (i : Fin n) : Prop :=
  (∃ S : Finset (Fin n), S.card = r ∧ Recovers c i S) ∧ ∀ S : Finset (Fin n), S.card < r → ¬ Recovers c i S

def LocGt {n k r : Nat} {F : Type*} [Field F] (c : Fin n → Fin k → F) (i : Fin n) : Prop :=
  (∃ S : Finset (Fin n), Recovers c i S) ∧ ∀ S : Finset (Fin n), S.card ≤ r → ¬ Recovers c i S

def claim_1 : Prop :=
  ∀ (n k d r : Nat) (F : Type*) [Field F] [Fintype F] [Nontrivial F]
    (c : Fin n → Fin k → F),
    0 < r →
    r ∣ k →
    r < k →
    r < d + 3 →
    2 ≤ d →
    n = k + k / r + d - 2 →
    (∀ S : Finset (Fin n),
      Module.finrank F (Submodule.span F (c '' (S : Set (Fin n)))) ≤ k - 1 →
      S.card ≤ n - d) →
    (∃ I0 : Finset (Fin n),
      Module.finrank F (Submodule.span F (c '' (I0 : Set (Fin n)))) = k ∧
      ∀ i ∈ I0, ∃ S : Finset (Fin n), S.card ≤ r ∧ Recovers c i S) →
    (∃ e : Fin k → Fin n, Function.Injective e ∧
      ∀ i : Fin k, c (e i) = fun j : Fin k => if j = i then 1 else 0) →
    ∃ I Cprime Cdoubleprime : Finset (Fin n),
      Disjoint I Cprime ∧
      Disjoint (I ∪ Cprime) Cdoubleprime ∧
      I ∪ Cprime ∪ Cdoubleprime = Finset.univ ∧
      (∀ i ∈ I ∪ Cprime, LocEq (r := r) c i) ∧
      (∀ i ∈ Cdoubleprime, LocGt (r := r) c i)

end Audit.A3759s51
