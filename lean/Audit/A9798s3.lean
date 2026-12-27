import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9798s3

def baseLaw {L : Type} [Lattice L] [BoundedOrder L] (T : L → L → L) : Prop :=
  (∀ a : L, T ⊤ a = a) ∧
  (∀ a b c : L, b ≤ c → T a b ≤ T a c) ∧
  (∀ a b : L, T a b = T b a)

def pseudoLaw {L : Type} [Lattice L] [BoundedOrder L] (T : L → L → L) : Prop :=
  baseLaw T ∧ ∀ a : L, T ⊥ a = ⊥

def tLaw {L : Type} [Lattice L] [BoundedOrder L] (T : L → L → L) : Prop :=
  baseLaw T ∧ ∀ a b c : L, T (T a b) c = T a (T b c)

def lcLaw {L : Type} [CompleteLattice L] (T : L → L → L) : Prop :=
  ∀ a : L, ∀ S : Set L, S.Nonempty → T a (sSup S) = sSup (T a '' S)

def brouwerLaw (L : Type) [CompleteLattice L] : Prop :=
  ∀ a b : L, ∃ r : L, ∀ x : L, a ⊓ x ≤ b ↔ x ≤ r

def claim_1 : Prop :=
  ∀ (L : Type) [CompleteLattice L] [Nontrivial L], brouwerLaw L →
    (∃ T : L → L → L, tLaw T ∧ lcLaw T) ∧
    (∃ T : L → L → L, pseudoLaw T ∧ lcLaw T)

end Audit.A9798s3
