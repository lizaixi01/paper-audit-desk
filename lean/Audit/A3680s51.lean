import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3680s51

def LocAtMost {K : Type*} [Field K] {k n r : ℕ} (c : Fin n → Fin k → K) (i : Fin n) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ r ∧ i ∉ S ∧
    c i ∈ Submodule.span K ((fun j => c j) '' (S : Set (Fin n)))

def LocEq {K : Type*} [Field K] {k n r : ℕ} (c : Fin n → Fin k → K) (i : Fin n) : Prop :=
  LocAtMost (r := r) c i ∧
    ∀ S : Finset (Fin n), i ∉ S →
      c i ∈ Submodule.span K ((fun j => c j) '' (S : Set (Fin n))) →
      r ≤ S.card

def LocGt {K : Type*} [Field K] {k n r : ℕ} (c : Fin n → Fin k → K) (i : Fin n) : Prop :=
  ∀ S : Finset (Fin n), i ∉ S →
    c i ∈ Submodule.span K ((fun j => c j) '' (S : Set (Fin n))) →
    r < S.card

def HasDistance {K : Type*} [Field K] {k n d : ℕ} (c : Fin n → Fin k → K) : Prop :=
  ∀ S : Finset (Fin n),
    Module.finrank K
        (Submodule.span K ((fun j => c j) '' (S : Set (Fin n)))) ≤ k - 1 →
    S.card ≤ n - d

def HasInfoLoc {K : Type*} [Field K] {k n r : ℕ} (c : Fin n → Fin k → K) : Prop :=
  ∃ I : Finset (Fin n), I.card = k ∧
    Module.finrank K
        (Submodule.span K ((fun j => c j) '' (I : Set (Fin n)))) = k ∧
    ∀ i ∈ I, LocAtMost (r := r) c i

def claim_1 : Prop :=
  ∀ (k n d r : ℕ) (K : Type*) [Field K] [Fintype K]
    (c : Fin n → Fin k → K),
    (hk : k ≤ n) →
    0 < r →
    r < k →
    r ∣ k →
    r < d + 3 →
    (n : ℤ) - (k : ℤ) = (k / r : ℤ) + (d : ℤ) - 2 →
    Module.finrank K (Submodule.span K (Set.range c)) = k →
    HasDistance (d := d) c →
    HasInfoLoc (r := r) c →
    (∀ i : Fin k, c (Fin.castLE hk i) = Pi.single i 1) →
    ∃ I C' C'' : Finset (Fin n),
      I ∪ C' ∪ C'' = Finset.univ ∧
      Disjoint I C' ∧ Disjoint I C'' ∧ Disjoint C' C'' ∧
      (∀ i ∈ I ∪ C', LocEq (r := r) c i) ∧
      (∀ i ∈ C'', LocGt (r := r) c i)

end Audit.A3680s51
