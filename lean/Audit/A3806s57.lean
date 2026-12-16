import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s57

open scoped Classical in
noncomputable def suppVec {F : Type*} [Field F] {k : ℕ}
    (v : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter (fun i => v i ≠ 0)

noncomputable def hamWt {F : Type*} [Field F] {k : ℕ}
    (v : Fin k → F) : ℕ :=
  (suppVec v).card

noncomputable def spanPts {F : Type*} [Field F] {k n : ℕ}
    (C : Fin n → (Fin k → F)) (S : Finset (Fin n)) :
    Submodule F (Fin k → F) :=
  Submodule.span F (C '' (S : Set (Fin n)))

def hasDistance {F : Type*} [Field F] {k n : ℕ}
    (C : Fin n → (Fin k → F)) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n),
    Module.finrank F (spanPts C S) < k → S.card ≤ n - d

def fullRankPts {F : Type*} [Field F] {k n : ℕ}
    (C : Fin n → (Fin k → F)) : Prop :=
  Module.finrank F (spanPts C Finset.univ) = k

def hasLocAtMost {F : Type*} [Field F] {k n : ℕ}
    (C : Fin n → (Fin k → F)) (r : ℕ) (i : Fin n) : Prop :=
  ∃ (R : Finset (Fin n)) (lam : Fin n → F), R.card ≤ r ∧
    C i = ∑ j ∈ R, lam j • C j

def infoLocality {F : Type*} [Field F] {k n : ℕ}
    (C : Fin n → (Fin k → F)) (r : ℕ) : Prop :=
  ∃ I : Finset (Fin n),
    Module.finrank F (spanPts C I) = k ∧
    ∀ i ∈ I, hasLocAtMost C r i

def systematicCode {F : Type*} [Field F] {k n : ℕ}
    (C : Fin n → (Fin k → F)) : Prop :=
  ∃ f : Fin k → Fin n, Function.Injective f ∧
    ∀ m : Fin k, C (f m) = Pi.single m 1

def canonicalCode {F : Type*} [Field F] {k n : ℕ}
    (C : Fin n → (Fin k → F)) (r d : ℕ) : Prop :=
  ∃ (I C1 C2 : Finset (Fin n)),
    (I ∩ C1 = ∅ ∧ I ∩ C2 = ∅ ∧ C1 ∩ C2 = ∅) ∧
    I ∪ C1 ∪ C2 = Finset.univ ∧
    I.card = k ∧
    (∀ m : Fin k, ∃ i ∈ I, C i = Pi.single m 1) ∧
    C1.card = k / r ∧
    (∀ i ∈ C1, hamWt (C i) = r) ∧
    (∀ i ∈ C1, ∀ j ∈ C1, i ≠ j →
      suppVec (C i) ∩ suppVec (C j) = ∅) ∧
    (∀ m : Fin k, ∃ i ∈ C1, m ∈ suppVec (C i)) ∧
    C2.card = d - 2 ∧
    (∀ i ∈ C2, hamWt (C i) = k)

def claim_1 : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F) (r k d n : ℕ),
    0 < d ∧ r ∣ k ∧ r < k ∧ ¬ (r < d + 3) ∧
    n = k + k / r + d - 2 ∧
    ∃ C : Fin n → (Fin k → F),
      systematicCode C ∧ infoLocality C r ∧ fullRankPts C ∧
      hasDistance C d ∧ ¬ canonicalCode C r d

end Audit.A3806s57
