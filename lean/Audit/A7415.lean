import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7415

open SimpleGraph

-- 邻点集 N(v)。
def nbrs {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  G.neighborFinset v

-- 闭邻域 N[v]。
def closedNbrs {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  nbrs G v ∪ {v}

-- 顶点度数 d(v)。
def deg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (nbrs G v).card

-- 边集 M 的端点集 V(M)。
def edgeEnds {V : Type*} [DecidableEq V] (M : Finset (Sym2 V)) : Finset V :=
  M.biUnion Sym2.toFinset

-- M 是导出匹配：M 的边都在 G 中，V(M) 中每个点恰在 M 的一条边上，V(M) 之间除 M 的边外没有别的边。
def IsInducedMatching {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeFinset) ∧
  (∀ x ∈ edgeEnds M, ∃! e, e ∈ M ∧ x ∈ e) ∧
  (∀ x ∈ edgeEnds M, ∀ y ∈ edgeEnds M, G.Adj x y → Sym2.mk x y ∈ M)

-- 最大导出匹配：边数最多的导出匹配。
def IsMaximumInducedMatching {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) : Prop :=
  IsInducedMatching G M ∧ ∀ M' : Finset (Sym2 V), IsInducedMatching G M' → M'.card ≤ M.card

-- AIM 删除集：删掉 S 后剩下的图是导出匹配。
def IsAimDeletionSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Prop :=
  ∃ M : Finset (Sym2 V), IsInducedMatching G M ∧ edgeEnds M = Sᶜ

-- 最小 AIM 删除集：基数最小的 AIM 删除集。
def IsMinimumAimDeletionSet {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Prop :=
  IsAimDeletionSet G S ∧ ∀ S' : Finset V, IsAimDeletionSet G S' → S.card ≤ S'.card

-- AIM crown decomposition (C,H,R)：V 的划分，C-R 无边，G[C] 是导出匹配，
-- 且有从 H 到 G[C] 的边集的单射，每个 h 与其像边的某个端点相邻。
def IsAimCrownDecomposition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C H R : Finset V) : Prop :=
  C ∪ H ∪ R = Finset.univ ∧
  C ∩ H = ∅ ∧ C ∩ R = ∅ ∧ H ∩ R = ∅ ∧
  (∀ c ∈ C, ∀ r ∈ R, ¬ G.Adj c r) ∧
  (∀ c ∈ C, ((nbrs G c) ∩ C).card = 1) ∧
  ∃ M : V → Sym2 V,
    (∀ h ∈ H, M h ∈ G.edgeFinset) ∧
    (∀ h ∈ H, ∀ x : V, x ∈ M h → x ∈ C) ∧
    (∀ h ∈ H, ∃ u : V, u ∈ M h ∧ G.Adj u h) ∧
    (∀ h₁ ∈ H, ∀ h₂ ∈ H, M h₁ = M h₂ → h₁ = h₂)

-- v 支配它的邻居 u：N[u] 包含于 N[v]（定义本身就要求 u 是 v 的邻居）。
def Dominates {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) : Prop :=
  G.Adj v u ∧ closedNbrs G u ⊆ closedNbrs G v

-- 短圈 u₀u₁u₂u₃：四点的圈，u₀ 与 u₃ 度数至少 2，u₁ 与 u₂ 度数为 2。
def IsShortCycle {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u₀ u₁ u₂ u₃ : V) : Prop :=
  G.Adj u₀ u₁ ∧ G.Adj u₁ u₂ ∧ G.Adj u₂ u₃ ∧ G.Adj u₃ u₀ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₃ ∧
  2 ≤ deg G u₀ ∧ deg G u₁ = 2 ∧ deg G u₂ = 2 ∧ 2 ≤ deg G u₃

-- 短链 u₀u₁u₂u₃：路径，首尾度数至少 3，中间两点度数为 2（允许 u₃ = u₀）。
def IsShortChain {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u₀ u₁ u₂ u₃ : V) : Prop :=
  G.Adj u₀ u₁ ∧ G.Adj u₁ u₂ ∧ G.Adj u₂ u₃ ∧
  3 ≤ deg G u₀ ∧ deg G u₁ = 2 ∧ deg G u₂ = 2 ∧ 3 ≤ deg G u₃

-- 好短链：u₃ ≠ u₀ 且 u₃ 与 u₀ 之间没有边。
def IsGoodShortChain {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u₀ u₁ u₂ u₃ : V) : Prop :=
  IsShortChain G u₀ u₁ u₂ u₃ ∧ u₃ ≠ u₀ ∧ ¬ G.Adj u₀ u₃

-- Lemma 5：给定 AIM crown decomposition，存在包含 H 的最小 AIM 删除集。
def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (C H R : Finset V),
    IsAimCrownDecomposition G C H R → ∃ S : Finset V, IsMinimumAimDeletionSet G S ∧ H ⊆ S

-- Lemma 8：若 v 支配 u 且某个最大导出匹配含 v，则某个最大导出匹配含边 vu。
def claim_2 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V),
    Dominates G v u →
    (∃ M : Finset (Sym2 V), IsMaximumInducedMatching G M ∧ v ∈ edgeEnds M) →
    ∃ M' : Finset (Sym2 V), IsMaximumInducedMatching G M' ∧ Sym2.mk v u ∈ M'

-- Lemma 10：有短圈 u₀u₁u₂u₃ 时，存在含边 u₁u₂ 的最大导出匹配。
def claim_3 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u₀ u₁ u₂ u₃ : V),
    IsShortCycle G u₀ u₁ u₂ u₃ →
    ∃ M : Finset (Sym2 V), IsMaximumInducedMatching G M ∧ Sym2.mk u₁ u₂ ∈ M

-- Lemma 11：有好短链 u₀u₁u₂u₃ 时，存在含 u₁ 或 u₂ 的最大导出匹配。
def claim_4 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u₀ u₁ u₂ u₃ : V),
    IsGoodShortChain G u₀ u₁ u₂ u₃ →
    ∃ M : Finset (Sym2 V), IsMaximumInducedMatching G M ∧ (u₁ ∈ edgeEnds M ∨ u₂ ∈ edgeEnds M)

end Audit.A7415
