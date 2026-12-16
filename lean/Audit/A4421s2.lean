import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4421s2

open Filter
open scoped Classical Topology

abbrev Fam (n : ℕ) := Finset (Finset (Fin n))

def vertices (n r : ℕ) : Fam n :=
  Finset.powersetCard r Finset.univ

noncomputable def edges {n : ℕ} (A : Fam n) : Finset (Fam n) :=
  (A.powersetCard 2).filter fun B => (B : Set (Finset (Fin n))).Pairwise Disjoint

def degree {n : ℕ} (A : Fam n) (x : Fin n) : ℕ :=
  (A.filter fun S => x ∈ S).card

def claim_1 : Prop :=
  ∀ n r : ℕ, 1 ≤ r → r ≤ n → ∀ A ⊆ vertices n r,
    A.card.choose 2 ≤ (edges A).card + ∑ x, (degree A x).choose 2

end Audit.A4421s2
