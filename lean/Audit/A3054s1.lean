import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3054s1

def IsCliqueSet {V : Type} (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v

def IsStableSet {V : Type} (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ G.Adj u v

noncomputable def cliqueNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ s : Finset V, IsCliqueSet G s ∧ s.card = n}

noncomputable def stableNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ s : Finset V, IsStableSet G s ∧ s.card = n}

def IsPerfectGraph {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ s : Finset V,
    (G.induce (s : Set V)).chromaticNumber =
      (cliqueNumber (G.induce (s : Set V)) : ℕ∞)

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPerfectGraph G →
      (Real.sqrt (Fintype.card V : ℝ) ≤ (cliqueNumber G : ℝ) ∨
        Real.sqrt (Fintype.card V : ℝ) ≤ (stableNumber G : ℝ))

end Audit.A3054s1
