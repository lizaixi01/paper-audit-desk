import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3806s51

open Finset
open scoped Classical

def repairsIn {F J : Type} [Field F] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (j : J) (S : Finset J) : Prop :=
  j ∉ S ∧ C j ∈ Submodule.span F (C '' (S : Set J))

def repairAtMost {F J : Type} [Field F] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (j : J) (r : ℕ) : Prop :=
  ∃ S : Finset J, repairsIn C j S ∧ S.card ≤ r

def exactLocality {F J : Type} [Field F] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (j : J) (r : ℕ) : Prop :=
  IsLeast {m : ℕ | ∃ S : Finset J, repairsIn C j S ∧ S.card = m} r

noncomputable def encodedWeight {F J : Type} [Field F] [Fintype J] {k : ℕ}
    (C : J → Fin k → F) (x : Fin k → F) : ℕ :=
  (univ.filter fun j => (C j ⬝ᵥ x) ≠ 0).card

def groupLocalities {F J : Type} [Field F] [Fintype J] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (I L H : Finset J) (r d : ℕ) : Prop :=
  I ∪ L ∪ H = univ ∧ Disjoint I L ∧ Disjoint L H ∧ Disjoint I H ∧
  L.card = k / r ∧ H.card = d - 2 ∧
  (∀ i ∈ I, exactLocality C i r) ∧ (∀ i ∈ L, exactLocality C i r) ∧
  (∀ i ∈ H, ∀ S : Finset J, repairsIn C i S → r < S.card)

def shortGenerators {F J : Type} [Field F] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (r : ℕ) : Set (Fin k → F) :=
  {x | ∃ j, C j = x ∧ repairAtMost C j r}

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (J : Type) [Fintype J] [DecidableEq J]
    (k r d : ℕ) (C : J → Fin k → F),
    Function.Injective C → (0 < k ∧ 0 < d) → 0 < r → r ∣ k → r < k →
    Fintype.card J + 2 = k + k / r + d → r < d + 3 →
    Module.finrank F (Submodule.span F (Set.range C)) = k →
    (∀ x : Fin k → F, x ≠ 0 → d ≤ encodedWeight C x) →
    Module.finrank F (Submodule.span F (shortGenerators C r)) = k →
    ∃ I L H, I.card = k ∧ groupLocalities C I L H r d

end Audit.A3806s51
