import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9699s1

/-- A finite rooted tree whose vertices carry labels in `α`. -/
inductive WTree (α : Type) : Type where
  | mk (label : α) (children : List (WTree α)) : WTree α

def wtLabel {α : Type} : WTree α → α
  | WTree.mk a _ => a

def wtChildren {α : Type} : WTree α → List (WTree α)
  | WTree.mk _ cs => cs

/-- All vertices of a finite rooted tree, listed once. -/
def wtNodes {α : Type} : WTree α → List (WTree α)
  | WTree.mk a cs => WTree.mk a cs :: cs.flatMap wtNodes

/-- The labels of the immediate children of a vertex, as a list. -/
def wtChildLabelList {α : Type} (T : WTree α) : List α :=
  (wtChildren T).map wtLabel

variable {α : Type}

/-- The closed neighbourhood of `a` in the dependency graph. -/
noncomputable def closedNbr [Fintype α] [DecidableEq α] (G : SimpleGraph α) (a : α) : Finset α := by
  classical
  exact Finset.univ.filter (fun b => b = a ∨ G.Adj a b)

/-- A set of events is independent in the dependency graph. -/
def IsIndepSet (G : SimpleGraph α) (I : Finset α) : Prop :=
  ∀ b ∈ I, ∀ c ∈ I, b ≠ c → ¬ G.Adj b c

/-- The independent subsets of the closed neighbourhood of `a`. -/
noncomputable def indepSets [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (a : α) : Finset (Finset α) := by
  classical
  exact (closedNbr G a).powerset.filter (fun I => IsIndepSet G I)

/-- The normalizing denominator `∑_{I ⊆ \bar Γ(A), I indep.} ∏_{A ∈ I} μ_A`. -/
noncomputable def Zsum [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (μ : α → ℝ) (a : α) : ℝ := by
  classical
  exact ∑ I ∈ indepSets G a, ∏ A ∈ I, μ A

/-- The probability weight attached to choosing the independent set `I` among the
neighbours of `a`, in the rejection-sampled branching process, written with
`x_A = μ_A / (μ_A + 1)`. -/
noncomputable def w [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (μ : α → ℝ) (a : α) (I : Finset α) : ℝ := by
  classical
  let x : α → ℝ := fun A => μ A / (μ A + 1)
  exact (∏ u ∈ I, x u) * ∏ B ∈ (closedNbr G a) \ I, (1 - x B)

/-- Probability of producing a prescribed set `I` of child labels at a vertex
with label `a`, after rejecting non-independent sets. -/
noncomputable def nodeProb [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (μ : α → ℝ) (a : α) (I : Finset α) : ℝ := by
  classical
  exact w G μ a I / ∑ J ∈ indepSets G a, w G μ a J

/-- The probability that the modified branching process produces exactly the
tree `T`, as the product over its vertices of the probabilities of the
prescribed child sets. -/
noncomputable def processProb [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (μ : α → ℝ) : WTree α → ℝ
  | WTree.mk a cs =>
      nodeProb G μ a ((cs.map wtLabel).toFinset) *
        (cs.map (processProb G μ)).prod

/-- A rooted labelled tree is a strongly proper witness tree when every child
label lies in the closed neighbourhood of its parent label, the children of a
common vertex have distinct labels and form an independent set in the
dependency graph, and the same holds recursively. -/
def StronglyProper [DecidableEq α] (G : SimpleGraph α) (T : WTree α) : Prop :=
  match T with
  | WTree.mk a cs =>
      (∀ c ∈ cs, wtLabel c = a ∨ G.Adj a (wtLabel c)) ∧
      (∀ c₁ ∈ cs, ∀ c₂ ∈ cs, wtLabel c₁ = wtLabel c₂ → c₁ = c₂) ∧
      (∀ c₁ ∈ cs, ∀ c₂ ∈ cs, wtLabel c₁ ≠ wtLabel c₂ → ¬ G.Adj (wtLabel c₁) (wtLabel c₂)) ∧
      (∀ c ∈ cs, StronglyProper G c)

/-- Lemma 2.2 (Improved Branching Lemma).  For any strongly proper witness tree
`T` with root labelled `A₀`, the probability `p'_T` that the modified branching
process produces exactly `T` is
`μ_{A₀}⁻¹ ∏_{v∈T} μ_{A_v} / ∑_{I⊆\barΓ(A_v), I indep.} ∏_{A∈I} μ_A`. -/
def claim_1 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (μ : α → ℝ), (∀ A, 0 < μ A) → ∀ T : WTree α,
      StronglyProper G T →
        processProb G μ T =
          (μ (wtLabel T))⁻¹ *
            ((wtNodes T).map (fun v => μ (wtLabel v) / Zsum G μ (wtLabel v))).prod

end Audit.A9699s1
