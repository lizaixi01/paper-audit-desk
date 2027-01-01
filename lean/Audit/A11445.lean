import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11445

-- [REPAIR] SAFE_GENERALIZATION: Allow any finite size, real capacities and costs, and symmetric nonnegative distance tables with zero diagonal.
-- These tables include the road shortest-path distances at lines 427–461.
-- No triangle inequality is used. At size zero there is no node to check.
structure EVData (n : ℕ) where
  d : Fin n → Fin n → ℝ
  diag : ∀ i, d i i = 0
  symm : ∀ i j, d i j = d j i
  nonneg : ∀ i j, 0 ≤ d i j
  D : ℝ
  range_nonneg : 0 ≤ D
  α : ℝ
  discount : 0 < α ∧ α ≤ 1
  f : Fin n → ℝ
  F : Fin n → ℝ
  c : Fin n → ℝ

variable {n : ℕ}

-- The closed service neighborhood at line 453 and edges of the modified
-- graph at line 459 use different radii. Only the latter exclude the diagonal.
noncomputable def evNear (A : EVData n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => A.d i j ≤ A.α * A.D)

def evEdge (A : EVData n) (i j : Fin n) : Prop :=
  i ≠ j ∧ A.d i j ≤ A.D

def evBase (A : EVData n) (x : Fin n → ℝ) : Prop :=
  (∀ j, x j = 0 ∨ x j = 1) ∧
  (∀ i, A.F i ≤ ∑ j ∈ evNear A i, A.f j * x j)

-- Induced graph interpretation of C3 at line 461.
def evConnected (A : EVData n) (x : Fin n → ℝ) : Prop :=
  (∃ i, x i = 1) ∧
    ∀ i j, x i = 1 → x j = 1 →
      Relation.ReflTransGen (fun u v => x u = 1 ∧ evEdge A u v ∧ x v = 1) i j

-- [REPAIR] SAFE_GENERALIZATION: Cover both the graph-only incoming sum at line 500 (false) and the virtual source inflow at line 998 (true).
-- Keep the MIP of lines 498–502 with continuous flows projected out.
-- We do not assert that the two conventions are equivalent.
def evFlows (A : EVData n) (countSource : Bool) (x : Fin n → ℝ) : Prop := by
  classical
  exact ∃ (residue supply : Fin n → ℝ) (y : Fin n → Fin n → Fin n → ℝ),
    ∀ i, residue i + supply i = (n : ℝ) ∧
      0 ≤ supply i ∧ supply i ≤ (n : ℝ) * x i * x i ∧
      (∀ j k, evEdge A j k → 0 ≤ y i j k ∧ y i j k ≤ (n : ℝ) * x i * x k) ∧
      (∀ k, (if countSource = true ∧ k = i then supply i else 0) +
          (∑ j, if evEdge A j k then y i j k else 0) =
        x i * x k + (∑ l, if evEdge A k l then y i k l else 0)) ∧
      x i * (∑ j, x j) = supply i ∧ 0 ≤ residue i

noncomputable def evCost (A : EVData n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, A.c i * x i

def evFeasible (A : EVData n) (R : (Fin n → ℝ) → Prop) (x : Fin n → ℝ) : Prop :=
  evBase A x ∧ R x

def evOptimal (A : EVData n) (R : (Fin n → ℝ) → Prop) (x : Fin n → ℝ) : Prop :=
  evFeasible A R x ∧ ∀ z, evFeasible A R z → evCost A x ≤ evCost A z

def evHits (A : EVData n) (x : Fin n → ℝ) : Prop :=
  ∀ i, ∃ j ∈ evNear A i, x j = 1 ∧ (i = j ∨ evEdge A i j)

-- Method III, restricted to fixing an anchor in the same optimization problem.
def evAnchors (A : EVData n) (R : (Fin n → ℝ) → Prop) (x : Fin n → ℝ) : Prop :=
  ∀ i, ∃ j ∈ evNear A i, evOptimal A (fun z => R z ∧ z j = 1) x

-- [REPAIR] SAFE_GENERALIZATION: Prove Theorem 3 for all binary covering placements and the anchor consequence for any additional constraint.
-- Retain the optimal solutions with either flow convention or induced connectivity.
def claim_1 : Prop :=
  ∀ (m : ℕ) (A : EVData m), (∀ i, 0 < A.F i) →
    (∀ countSource x, evOptimal A (evFlows A countSource) x → evHits A x) ∧
    (∀ x, evOptimal A (evConnected A) x → evHits A x) ∧
    (∀ x, evBase A x → evHits A x) ∧
    (∀ R x, evOptimal A R x → evHits A x ∧ evAnchors A R x)

theorem prove_claim_1 : claim_1 := by
  intro m A hF
  have hit : ∀ x, evBase A x → evHits A x := by
    intro x hx i
    by_cases hi : x i = 1
    · refine ⟨i, ?_, hi, Or.inl rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [A.diag]
      exact mul_nonneg A.discount.1.le A.range_nonneg
    have chosen : ∃ j ∈ evNear A i, x j = 1 := by
      by_contra h
      have hp : 0 < ∑ j ∈ evNear A i, A.f j * x j :=
        lt_of_lt_of_le (hF i) (hx.2 i)
      apply (ne_of_gt hp)
      apply Finset.sum_eq_zero
      intro j hj
      have hj0 : x j = 0 := (hx.1 j).resolve_right (fun hj1 => h ⟨j, hj, hj1⟩)
      rw [hj0, mul_zero]
    obtain ⟨j, hj, hj1⟩ := chosen
    refine ⟨j, hj, hj1, Or.inr ⟨?_, ?_⟩⟩
    · exact fun hij => hi (hij.symm ▸ hj1)
    · have hd : A.d i j ≤ A.α * A.D := (Finset.mem_filter.mp hj).2
      exact hd.trans (mul_le_of_le_one_left A.range_nonneg A.discount.2)
  refine ⟨fun _ x hx => hit x hx.1.1, fun x hx => hit x hx.1.1, hit, ?_⟩
  intro R x hx
  have hhit := hit x hx.1.1
  refine ⟨hhit, ?_⟩
  intro i
  obtain ⟨j, hj, hj1, _⟩ := hhit i
  refine ⟨j, hj, ⟨hx.1.1, hx.1.2, hj1⟩, ?_⟩
  exact fun z hz => hx.2 z ⟨hz.1, hz.2.1⟩

end Audit.A11445
