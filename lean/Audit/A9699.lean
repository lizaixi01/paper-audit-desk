import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9699

-- Closed neighborhood. Each label, including the parent's own label, is tested once.
def candidates {E : Type} [Fintype E] [DecidableEq E]
    (G : SimpleGraph E) [DecidableRel G.Adj] (a : E) : Finset E :=
  Finset.univ.filter fun b => b = a ∨ G.Adj a b

-- All independent subsets, including the empty set and the full set if independent.
def accepted {E : Type} [Fintype E] [DecidableEq E]
    (G : SimpleGraph E) [DecidableRel G.Adj] (a : E) : Finset (Finset E) :=
  (candidates G a).powerset.filter fun I => ∀ b ∈ I, ∀ c ∈ I, ¬ G.Adj b c

-- The root has no incoming edge. Its dummy parent pointer is never a child edge.
def childrenOf {V : Type} [Fintype V] [DecidableEq V]
    (root : V) (parent : V → V) (v : V) : Finset V :=
  Finset.univ.filter fun u => u ≠ root ∧ parent u = v

-- L194 permits extra dependency edges. Overlap is tested on actual variables.
def isDependency {E X : Type} (G : SimpleGraph E) (uses : E → Finset X) : Prop :=
  ∀ a b : E, a ≠ b → ¬ G.Adj a b → Disjoint (uses a) (uses b)

-- L263 allows a label to repeat along an edge. Siblings have distinct labels
-- and their label set is independent, as required at L298-304.
def stronglyProper {E V X : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (G : SimpleGraph E) [DecidableRel G.Adj] (uses : E → Finset X)
    (root : V) (parent : V → V) (lab : V → E) : Prop :=
  parent root = root ∧
  (∀ u : V, ∃ n : ℕ, parent^[n] u = root) ∧
  ∀ v : V,
    (∀ u ∈ childrenOf root parent v,
      lab u = lab v ∨ ¬ Disjoint (uses (lab u)) (uses (lab v))) ∧
    Set.InjOn lab (↑(childrenOf root parent v) : Set V) ∧
    (childrenOf root parent v).image lab ∈ accepted G (lab v)

noncomputable def trialRate {E : Type} (μ : E → ℝ) (a : E) : ℝ :=
  μ a / (μ a + 1)

-- Probability of the indicated child set in one round before the independence test.
noncomputable def trialWeight {E : Type} [DecidableEq E] (μ : E → ℝ)
    (S I : Finset E) : ℝ :=
  (∏ b ∈ I, trialRate μ b) * ∏ b ∈ S \ I, (1 - trialRate μ b)

-- L310-312 and L324-333 give the normalized law after independent restarts.
-- The product specifies all offspring, including the empty sets at the leaves.
noncomputable def exactTreeProb {E V : Type} [Fintype E] [DecidableEq E]
    [Fintype V] [DecidableEq V] (G : SimpleGraph E) [DecidableRel G.Adj]
    (μ : E → ℝ) (root : V) (parent : V → V) (lab : V → E) : ℝ :=
  ∏ v : V, trialWeight μ (candidates G (lab v)) ((childrenOf root parent v).image lab) /
    (∑ I ∈ accepted G (lab v), trialWeight μ (candidates G (lab v)) I)

-- [REPAIR] IMPLICIT_GUARD: witness trees are finite, as built from finitely many steps
-- at L263-271 and used in the finite product reindexing at L344. No size bound is fixed.
-- [REPAIR] TYPO_FIX: the numerator in L319 has a free u. Read it as the label of v,
-- since L344 counts each nonroot vertex once and the inverse root factor cancels the root.
def claim_1 : Prop :=
  ∀ (E V X : Type) [Fintype X] [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (G : SimpleGraph E) [DecidableRel G.Adj] (uses : E → Finset X), isDependency G uses →
  ∀ μ : E → ℝ, (∀ a, 0 < μ a) →
  ∀ (A₀ : E) (root : V) (parent : V → V) (lab : V → E),
    lab root = A₀ → stronglyProper G uses root parent lab →
    exactTreeProb G μ root parent lab =
      (μ A₀)⁻¹ * ∏ v : V, μ (lab v) /
        (∑ I ∈ accepted G (lab v), ∏ b ∈ I, μ b)

end Audit.A9699
