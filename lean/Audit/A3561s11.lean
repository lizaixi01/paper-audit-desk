import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s11

/-- p ∈ Ass(R/I^t), i.e. p is prime and p = (I^t : c) for some c ∈ R. -/
def inAss {R : Type} [CommRing R] (I : Ideal R) (t : ℕ) (p : Ideal R) : Prop :=
  p.IsPrime ∧ ∃ c : R, (I ^ t).colon (Ideal.span {c}) = p

/--
Theorem (a) and (b) about associated primes of powers of ideals of covers.
The combinatorial notions (clutter, ideal of covers, induced subclutter on
the vertices in p, critical chromaticity, perfect graph, clique of a given
size) are taken as abstract predicates.
-/
def claim_1 : Prop :=
  (∀ (X : Type) (C : Set (Set X)) (R : Type) [CommRing R] (I : Ideal R)
      (isIdealOfCovers : Ideal R → Set (Set X) → Prop)
      (inducedSubclutter : Ideal R → Set (Set X))
      (criticallyChromatic : Set (Set X) → ℕ → Prop),
      isIdealOfCovers I C →
      ∀ (p : Ideal R) (d : ℕ),
        criticallyChromatic (inducedSubclutter p) (d + 1) →
        inAss I d p ∧ ∀ t : ℕ, t ≤ d - 1 → ¬ inAss I t p)
  ∧
  (∀ (X : Type) (G : Set (Set X)) (R : Type) [CommRing R] (I : Ideal R)
      (isIdealOfCovers : Ideal R → Set (Set X) → Prop)
      (isPerfectGraph : Set (Set X) → Prop)
      (inducedSubgraph : Ideal R → Set (Set X))
      (isCliqueOfSizeAtMost : Set (Set X) → ℕ → Prop),
      isPerfectGraph G →
      isIdealOfCovers I G →
      ∀ (p : Ideal R) (t : ℕ),
        inAss I t p ↔ isCliqueOfSizeAtMost (inducedSubgraph p) (t + 1))

end Audit.A3561s11
