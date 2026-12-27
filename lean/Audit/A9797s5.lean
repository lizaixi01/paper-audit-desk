import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9797s5

def pieces {A B L : Type} [PartialOrder A] [PartialOrder B] [PartialOrder L]
    (i : A → L) (j : B → L) : Prop :=
  (∀ a a', i a ≤ i a' ↔ a ≤ a') ∧ (∀ b b', j b ≤ j b' ↔ b ≤ b') ∧
  ∀ x : L, x ∈ Set.range i ∨ x ∈ Set.range j

def isGlued {A B L : Type} [CompleteLattice A] [CompleteLattice B] [PartialOrder L]
    (i : A → L) (j : B → L) : Prop :=
  pieces i j ∧ i ⊤ = j ⊥

def isOrdinal {A B L : Type} [PartialOrder A] [PartialOrder B] [PartialOrder L]
    (i : A → L) (j : B → L) : Prop :=
  pieces i j ∧ ∀ a b, i a < j b


def tri {K : Type} [CompleteLattice K] (T : K → K → K) : Prop :=
  (∀ a, T ⊤ a = a) ∧
  (∀ a b c, b ≤ c → T a b ≤ T a c) ∧
  (∀ a b, T a b = T b a) ∧
  (∀ a b c, T (T a b) c = T a (T b c))

def leftLaw {K : Type} [CompleteLattice K] (T : K → K → K) : Prop :=
  ∀ a (S : Set K), S.Nonempty → T a (sSup S) = sSup (T a '' S)

def ji {K : Type} [CompleteLattice K] (q : K) : Prop :=
  ∀ x y : K, q = x ⊔ y → q = x ∨ q = y

open scoped Classical in
noncomputable def weakest {K : Type} [CompleteLattice K] (x y : K) : K :=
  if x = ⊤ ∨ y = ⊤ then x ⊓ y else ⊥

def claim_1 : Prop :=
  ∀ (A B : Type) [CompleteLattice A] [CompleteLattice B] [Nontrivial A] [Nontrivial B]
    (L : Type) [CompleteLattice L] (i : A → L) (j : B → L),
    isOrdinal i j →
    i ⊥ = ⊥ ∧
    let E := Set.Iic (j ⊥)
    let inc : E → L := fun x => x.val
    let T : E → E → E := weakest
    isGlued inc j ∧ inc ⊤ = j ⊥ ∧
    ji (⊤ : E) ∧ (∀ q : E, ji q → ji (inc q)) ∧
    (∀ S : Set E, (⊤ : E) = sSup S → (⊤ : E) ∈ S) ∧
    tri T ∧ leftLaw T ∧ ∀ U : E → E → E, tri U → ∀ x y, T x y ≤ U x y

end Audit.A9797s5
