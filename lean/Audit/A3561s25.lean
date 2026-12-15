import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s25

structure Graph (V : Type*) where
  Adj : V → V → Prop
  loopless : ∀ v, ¬ Adj v v
  symmetric : ∀ u v, Adj u v → Adj v u

noncomputable def IsLeaf {V : Type*} (G : Graph V) (x : V) : Prop :=
  ∃! y, G.Adj x y

noncomputable def IsConnectedGraph {V : Type*} (G : Graph V) : Prop :=
  ∀ u v, Relation.ReflTransGen G.Adj u v

noncomputable def IsBipartiteGraph {V : Type*} (G : Graph V) : Prop :=
  ∃ c : V → Bool, ∀ u v, G.Adj u v → c u ≠ c v

noncomputable def HasOddCycle {n : ℕ} (G : Graph (Fin n)) (k : ℕ) : Prop :=
  ∃ p : ZMod (2 * k + 1) → Fin n,
    Function.Injective p ∧ ∀ x, G.Adj (p x) (p (x + 1))

noncomputable def HasUniqueOddCycle {n : ℕ} (G : Graph (Fin n)) : Prop :=
  ∀ k₁ k₂ : ℕ, HasOddCycle G k₁ → HasOddCycle G k₂ → k₁ = k₂

noncomputable def associatedPrimes {R : Type*} [CommRing R] (J : Ideal R) : Set (Ideal R) :=
  {p | p.IsPrime ∧ ∃ c : R, ∀ x : R, x * c ∈ J ↔ x ∈ p}

noncomputable def minimalPrimes {R : Type*} [CommRing R] (J : Ideal R) : Set (Ideal R) :=
  {p | p.IsPrime ∧ J ≤ p ∧ ∀ q : Ideal R, q.IsPrime → J ≤ q → q ≤ p → q = p}

noncomputable def producedAssociatedPrimes {R : Type*} [CommRing R] (J : Ideal R) : Set (Ideal R) :=
  associatedPrimes J \ minimalPrimes J

noncomputable def stabilityIndexSet {R : Type*} [CommRing R] (I : Ideal R) : Set ℕ :=
  {N | 0 < N ∧ ∀ t : ℕ, N ≤ t → associatedPrimes (I ^ t) = associatedPrimes (I ^ N)}

noncomputable def smallestStabilityIndex {R : Type*} [CommRing R] (I : Ideal R) : ℕ :=
  sInf (stabilityIndexSet I)

noncomputable def edgeIdealOfGraph (K : Type*) [Field K] {n : ℕ} (G : Graph (Fin n)) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {f | ∃ u v, G.Adj u v ∧ f = MvPolynomial.X u * MvPolynomial.X v}

noncomputable def purePowerIdeal (K : Type*) [Field K] {n r : ℕ}
    (idx : Fin r → Fin n) (pow : Fin r → ℕ) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span (Set.range fun j => (MvPolynomial.X (idx j)) ^ (pow j))

noncomputable def resultsOfTheoremGraphs (K : Type*) [Field K] {n : ℕ}
    (G : Graph (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) (N : ℕ) : Prop :=
  IsConnectedGraph G → ¬ IsBipartiteGraph G →
    (associatedPrimes (I ^ N) =
      minimalPrimes I ∪ producedAssociatedPrimes (I ^ N)) ∧
  (∀ k : ℕ, HasOddCycle G k → (∀ k' : ℕ, HasOddCycle G k' → k ≤ k') →
    N ≤ n - k - Nat.card {x : Fin n // IsLeaf G x}) ∧
  (HasUniqueOddCycle G →
    (∀ t : ℕ, associatedPrimes (I ^ t) =
      minimalPrimes I ∪ producedAssociatedPrimes (I ^ t)) ∧
    (∀ t : ℕ, associatedPrimes (I ^ t) ⊆ associatedPrimes (I ^ (t + 1)))) ∧
  (∀ p ∈ associatedPrimes (I ^ N),
    ∃ N₀ : ℕ, 0 < N₀ ∧ p ∈ producedAssociatedPrimes (I ^ N₀) ∧
      ∀ t : ℕ, N₀ ≤ t → p ∈ associatedPrimes (I ^ t))

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] (n : ℕ) (G : Graph (Fin n)) (r : ℕ)
    (idx : Fin r → Fin n) (pow : Fin r → ℕ),
    (∀ j, 1 ≤ pow j) →
    resultsOfTheoremGraphs K G
      (purePowerIdeal K idx pow + edgeIdealOfGraph K G)
      (smallestStabilityIndex (purePowerIdeal K idx pow + edgeIdealOfGraph K G))

end Audit.A3561s25
