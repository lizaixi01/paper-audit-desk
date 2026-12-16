import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s15

noncomputable def indSets {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.filter (fun s => ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v) Finset.univ

noncomputable def iOf {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (indSets G).card

noncomputable def independencePoly {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ I ∈ indSets G, lam ^ I.card

def Kdd (d : ℕ) : SimpleGraph (Fin d ⊕ Fin d) :=
  SimpleGraph.fromRel (fun a b => ∃ i j, a = Sum.inl i ∧ b = Sum.inr j)

def disjointUnionK (d t : ℕ) : SimpleGraph (Fin t × (Fin d ⊕ Fin d)) :=
  SimpleGraph.fromRel (fun a b => a.1 = b.1 ∧ (Kdd d).Adj a.2 b.2)

def claim_1 : Prop :=
  ∀ (d t : ℕ) (lam : ℝ), 0 ≤ lam →
    let N : ℕ := Fintype.card (Fin t × (Fin d ⊕ Fin d));
    let G : SimpleGraph (Fin t × (Fin d ⊕ Fin d)) := disjointUnionK d t;
    2 * d ∣ N ∧
    independencePoly G lam =
      (independencePoly (Kdd d) lam) ^ ((N : ℝ) / (2 * (d : ℝ))) ∧
    independencePoly G lam =
      (2 * (1 + lam) ^ d - 1) ^ ((N : ℝ) / (2 * (d : ℝ))) ∧
    (iOf G : ℝ) =
      (iOf (Kdd d) : ℝ) ^ ((N : ℝ) / (2 * (d : ℝ))) ∧
    (iOf G : ℝ) =
      ((2 : ℝ) ^ (d + 1) - 1) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s15
