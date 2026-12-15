import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2866s4

def IsMaximalClique {V : Type} (G : SimpleGraph V) (C : Finset V) : Prop :=
  G.IsClique (↑C : Set V) ∧
    ∀ D : Finset V, G.IsClique (↑D : Set V) → C ⊆ D → D = C

def IsDegeneracyOrdering {V : Type} [Fintype V]
    (G : SimpleGraph V) (d : ℕ) (pos : V → ℕ) : Prop :=
  Function.Injective pos ∧
    ∀ x : V, ({w | G.Adj x w ∧ pos x < pos w} : Set V).ncard ≤ d

noncomputable def bronKerboschDegeneracyOutput {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (pos : V → ℕ) : List (Finset V) := by
  classical
  exact (Finset.univ : Finset V).toList.flatMap fun v =>
    (Finset.univ.filter fun C =>
      IsMaximalClique G C ∧ v ∈ C ∧
        ∀ w : V, w ∈ C → pos v ≤ pos w).toList

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (d : ℕ) (pos : V → ℕ),
    IsDegeneracyOrdering G d pos →
    (bronKerboschDegeneracyOutput G pos).Nodup ∧
      (∀ C : Finset V, C ∈ bronKerboschDegeneracyOutput G pos ↔ IsMaximalClique G C)

end Audit.A2866s4
