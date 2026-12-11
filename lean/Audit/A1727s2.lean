import Mathlib

set_option autoImplicit false

namespace Audit.A1727s2

open Classical

def IsCliqueFinset {n : Nat} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v

noncomputable def cliqueNumberOf {n : Nat} (G : SimpleGraph (Fin n)) : Nat :=
  sSup {k : Nat | ∃ s : Finset (Fin n), IsCliqueFinset G s ∧ s.card = k}

noncomputable def largestCliqueContainingEdge {n : Nat} (G : SimpleGraph (Fin n)) (i j : Fin n) : Nat :=
  sSup {k : Nat | ∃ s : Finset (Fin n), IsCliqueFinset G s ∧ i ∈ s ∧ j ∈ s ∧ s.card = k}

noncomputable def weightOf {n : Nat} (G : SimpleGraph (Fin n)) (i j : Fin n) : Real :=
  if G.Adj i j then (largestCliqueContainingEdge G i j : Real) / ((largestCliqueContainingEdge G i j : Real) - 1) else 0

noncomputable def FofG {n : Nat} (G : SimpleGraph (Fin n)) (z : Fin n → Real) : Real :=
  ∑ i, ∑ j, z i * weightOf G i j * z j

noncomputable def supportOf {n : Nat} (z : Fin n → Real) : Finset (Fin n) :=
  Finset.univ.filter (fun i => z i ≠ 0)

def IsCompleteKPartiteOn {n : Nat} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : Nat) : Prop :=
  ∃ f : Fin n → Fin k, (∀ t : Fin k, ∃ i ∈ S, f i = t) ∧ (∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔ f u ≠ f v)

def claim_1 : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)), 2 ≤ cliqueNumberOf G →
    ∀ z : Fin n → Real, (∀ i, 0 ≤ z i) → (∑ i, z i) = 1 →
      FofG G z ≤ 1 ∧ (FofG G z = 1 ↔ IsCompleteKPartiteOn G (supportOf z) (cliqueNumberOf G))

end Audit.A1727s2
