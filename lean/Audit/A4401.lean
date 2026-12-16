import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4401

open scoped BigOperators

/-- 边集 S 的总权，w 是定义在无序顶点对上的实值函数。 -/
noncomputable def ew {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ S, w e

/-- 有限简单图的连通分支数。 -/
noncomputable def cc {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

/-- 从 G 中删去边集 S。 -/
def cutGraph {V : Type*} (G : SimpleGraph V) (S : Finset (Sym2 V)) : SimpleGraph V :=
  G.deleteEdges (S : Set (Sym2 V))

/-- S 是图 G 的一个 r-way split：S 只含 G 的边，删去 S 后连通分支数恰增加 r-1。 -/
def IsSplit {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (S : Finset (Sym2 V)) : Prop :=
  (S : Set (Sym2 V)) ⊆ G.edgeSet ∧ cc (cutGraph G S) = cc G + (r - 1)

/-- S 是图 G 的一个最小 r-way split。 -/
def IsMinSplit {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) (G : SimpleGraph V) (r : ℕ) (S : Finset (Sym2 V)) : Prop :=
  IsSplit G r S ∧ ∀ T : Finset (Sym2 V), IsSplit G r T → ew w S ≤ ew w T

/-- 论文中的函数 f(k,h)，按实数除法解释。 -/
noncomputable def ratioF (k h : ℕ) : ℝ :=
  ((2 - (h : ℝ) / (k : ℝ)) * ((h : ℝ) - 1)) / ((k : ℝ) - 1)

/-- 在非降序列中选择前 i-1 个已删边集之并。 -/
def previousCuts {V : Type*} [DecidableEq V]
    (C : ℕ → Finset (Sym2 V)) (i : ℕ) : Finset (Sym2 V) :=
  (Finset.Icc 1 (i - 1)).biUnion C

/-- h_1 到 h_q 非降，每个 C_i 是逐步删边后的图中一个最小 h_i-way split。 -/
def IsNondecreasingMinSeq {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) (G : SimpleGraph V) (q : ℕ)
    (h : ℕ → ℕ) (C : ℕ → Finset (Sym2 V)) : Prop :=
  1 ≤ q ∧
  (∀ i ∈ Finset.Icc 1 q, 2 ≤ h i) ∧
  (∀ i j, 1 ≤ i → i ≤ j → j ≤ q → h i ≤ h j) ∧
  (∀ i ∈ Finset.Icc 1 q,
    IsMinSplit w (cutGraph G (previousCuts C i)) (h i) (C i))

/-- Theorem 2.1：iterative-split 的通用近似比保证。 -/
def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ),
    G.Connected →
    (∀ e ∈ G.edgeSet, 0 < w e) →
    ∀ (k q : ℕ) (h : ℕ → ℕ) (C : ℕ → Finset (Sym2 V))
      (Cstar : Finset (Sym2 V)),
      IsNondecreasingMinSeq w G q h C →
      (∑ i ∈ Finset.Icc 1 q, (h i - 1)) = k - 1 →
      IsMinSplit w G k Cstar →
      ew w ((Finset.Icc 1 q).biUnion C) / ew w Cstar ≤
        2 - (∑ i ∈ Finset.Icc 1 q, ((h i).choose 2 : ℝ)) / (k.choose 2 : ℝ)

/-- iterative-h-split 的一次运行：p=floor((k-1)/(h-1))，r=(k-1) mod (h-1)。
r=0 时约定 C_0 为空集，使返回的并集有意义；r≠0 时 C_0 是 G 的最小 (r+1)-way split。 -/
def IsIterativeHRun {V : Type*} [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) (G : SimpleGraph V) (k h p r : ℕ)
    (C : ℕ → Finset (Sym2 V)) : Prop :=
  2 ≤ h ∧ h ≤ k ∧
  p = (k - 1) / (h - 1) ∧
  r = (k - 1) % (h - 1) ∧
  (r = 0 → C 0 = ∅) ∧
  (r ≠ 0 → IsMinSplit w G (r + 1) (C 0)) ∧
  (∀ i ∈ Finset.Icc 1 p,
    IsMinSplit w (cutGraph G ((Finset.range i).biUnion C)) h (C i))

/-- Corollary 2.2：iterative-h-split 的精确近似比保证（取等价的闭式表达）。 -/
def claim_2 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ),
    G.Connected →
    (∀ e ∈ G.edgeSet, 0 < w e) →
    ∀ (k h p r : ℕ) (C : ℕ → Finset (Sym2 V)) (Cstar : Finset (Sym2 V)),
      IsIterativeHRun w G k h p r C →
      IsMinSplit w G k Cstar →
      ew w ((Finset.range (p + 1)).biUnion C) / ew w Cstar ≤
        2 - (h : ℝ) / (k : ℝ) +
          (((h : ℝ) - 1 - (r : ℝ)) * (r : ℝ)) / ((k : ℝ) * ((k : ℝ) - 1))

/-- Lemma 3.1：最小 h-way split 相对于任意 k-way split 的权比上界。 -/
def claim_3 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ),
    (∀ e ∈ G.edgeSet, 0 < w e) →
    ∀ (h k : ℕ) (Ch Ck : Finset (Sym2 V)),
      1 ≤ h → max 2 h ≤ k →
      IsMinSplit w G h Ch →
      IsSplit G k Ck →
      ew w Ch / ew w Ck ≤ ratioF k h

/-- 分析引理中的 D。 -/
noncomputable def Dval (k a q : ℕ) (h : ℕ → ℕ) : ℝ :=
  ratioF (k - a) (h 1 - a) + ∑ i ∈ Finset.Icc 2 q, ratioF (k - a) (h i)

/-- 分析引理中的 F=max{D, f(k,a+1)+(1-f(k,a+1))D}。 -/
noncomputable def Fval (k a q : ℕ) (h : ℕ → ℕ) : ℝ :=
  max (Dval k a q h)
    (ratioF k (a + 1) + (1 - ratioF k (a + 1)) * Dval k a q h)

/-- Lemma 3.4：纯分析不等式 F <= sum_{i=1}^q f(k,h_i)。 -/
def claim_4 : Prop :=
  ∀ (q k a : ℕ) (h : ℕ → ℕ),
    2 ≤ q →
    2 ≤ h 1 →
    (∀ i, 1 ≤ i → i < q → h i ≤ h (i + 1)) →
    a ≤ h 1 - 1 →
    (∑ i ∈ Finset.Icc 1 q, (h i - 1)) ≤ k - 1 →
    Fval k a q h ≤ ∑ i ∈ Finset.Icc 1 q, ratioF k (h i)

/-- Theorem 3.5：非降最小 split 序列相对任意 k-way split 的加权上界。 -/
def claim_5 : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ),
    (∀ e ∈ G.edgeSet, 0 < w e) →
    ∀ (q k : ℕ) (h : ℕ → ℕ) (C : ℕ → Finset (Sym2 V))
      (Sk : Finset (Sym2 V)),
      IsNondecreasingMinSeq w G q h C →
      IsSplit G k Sk →
      (∑ i ∈ Finset.Icc 1 q, (h i - 1)) ≤ k - 1 →
      ew w ((Finset.Icc 1 q).biUnion C) ≤
        (∑ i ∈ Finset.Icc 1 q, ratioF k (h i)) * ew w Sk

end Audit.A4401
