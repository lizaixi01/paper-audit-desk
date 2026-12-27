import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9797s6

def pieces {A B L : Type} [PartialOrder A] [PartialOrder B] [PartialOrder L]
    (i : A → L) (j : B → L) : Prop :=
  (∀ a a', i a ≤ i a' ↔ a ≤ a') ∧ (∀ b b', j b ≤ j b' ↔ b ≤ b') ∧
  ∀ x : L, x ∈ Set.range i ∨ x ∈ Set.range j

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

def claim_1 : Prop :=
  ∀ (A B : Type) [CompleteLattice A] [CompleteLattice B] [Nontrivial A] [Nontrivial B]
    (L : Type) [CompleteLattice L] (i : A → L) (j : B → L),
    isOrdinal i j → ∀ T : L → L → L, tri T → leftLaw T →
      ∃ U : B → B → B,
        (∀ x y, T (j x) (j y) ∈ Set.range i → U x y = ⊥) ∧
        (∀ x y z, T (j x) (j y) = j z → U x y = z) ∧
        tri U ∧ leftLaw U

end Audit.A9797s6
