import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2754s1

def IntervalRepr {V : Type} (G : SimpleGraph V) (I : V → ℝ × ℝ) : Prop :=
  (∀ v : V, (I v).1 ≤ (I v).2) ∧
    ∀ u v : V, G.Adj u v ↔ ((I u).1 ≤ (I v).2 ∧ (I v).1 ≤ (I u).2)

def UnitRepr {V : Type} (G : SimpleGraph V) (I : V → ℝ × ℝ) : Prop :=
  IntervalRepr G I ∧ ∀ v : V, (I v).2 - (I v).1 = 1

def ProperRepr {V : Type} (G : SimpleGraph V) (I : V → ℝ × ℝ) : Prop :=
  IntervalRepr G I ∧
    ¬ ∃ u v : V, (I v).1 ≤ (I u).1 ∧ (I u).2 ≤ (I v).2 ∧ I u ≠ I v

def UnitIntervalGraph {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ I : V → ℝ × ℝ, UnitRepr G I

def IntervalGraph {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ I : V → ℝ × ℝ, IntervalRepr G I

def ProperIntervalGraph {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ I : V → ℝ × ℝ, ProperRepr G I

def HasInducedClaw {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c b d e : V,
    c ≠ b ∧ c ≠ d ∧ c ≠ e ∧ b ≠ d ∧ b ≠ e ∧ d ≠ e ∧
    G.Adj c b ∧ G.Adj c d ∧ G.Adj c e ∧
    ¬ G.Adj b d ∧ ¬ G.Adj b e ∧ ¬ G.Adj d e

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (UnitIntervalGraph G ↔ (IntervalGraph G ∧ ¬ HasInducedClaw G)) ∧
      (UnitIntervalGraph G ↔ ProperIntervalGraph G)

end Audit.A2754s1
