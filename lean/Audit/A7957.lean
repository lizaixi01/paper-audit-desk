import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7957

open scoped BigOperators

variable {α : Type} [Fintype α] [DecidableEq α]

/-- 接地拉普拉斯逆：在顶点 r 处接地，取拉普拉斯矩阵加上 r 处单位对角阵之后的逆矩阵。 -/
noncomputable def groundInv (G : SimpleGraph α) [DecidableRel G.Adj] (r : α) : Matrix α α ℝ :=
  (G.lapMatrix ℝ + Matrix.diagonal (fun i => if i = r then (1 : ℝ) else 0))⁻¹

/-- 电阻距离：M 为接地拉普拉斯逆，取 Ω i j = M i i + M j j - 2 M i j。在连通图上与接地点无关。 -/
noncomputable def resistance (G : SimpleGraph α) [DecidableRel G.Adj] (i j : α) : ℝ := by
  classical
  exact
    if h : Nonempty α then
      let r : α := h.some
      groundInv G r i i + groundInv G r j j - 2 * groundInv G r i j
    else 0

/-- 基尔霍夫指标 R(G)：所有顶点对电阻距离之和（按有序对求和再除以 2）。 -/
noncomputable def kirchhoff (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  (1/2) * ∑ i : α, ∑ j : α, resistance G i j

/-- 乘性度-基尔霍夫指标 R*(G)：按度乘积 d i * d j 加权。 -/
noncomputable def mulKirchhoff (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  (1/2) * ∑ i : α, ∑ j : α, (G.degree i : ℝ) * (G.degree j : ℝ) * resistance G i j

/-- 加性度-基尔霍夫指标 R+(G)：按度数和 d i + d j 加权。 -/
noncomputable def addKirchhoff (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  (1/2) * ∑ i : α, ∑ j : α, ((G.degree i : ℝ) + (G.degree j : ℝ)) * resistance G i j

/-- 细分图 S(G)：顶点类型为原顶点与边集的不交并，每条边插入一个顶点。 -/
abbrev subV (G : SimpleGraph α) : Type := α ⊕ G.edgeSet

noncomputable def subAdj (G : SimpleGraph α) : subV G → subV G → Prop
  | Sum.inl u, Sum.inl v => False
  | Sum.inl u, Sum.inr e => u = e.1.out.1 ∨ u = e.1.out.2
  | Sum.inr e, Sum.inl u => u = e.1.out.1 ∨ u = e.1.out.2
  | Sum.inr e, Sum.inr f => False

noncomputable def subdivision (G : SimpleGraph α) : SimpleGraph (subV G) where
  Adj := subAdj G
  symm := ⟨fun a b h => by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a => by cases a <;> exact id⟩

noncomputable instance instDecidableRelSubdivision (G : SimpleGraph α) [DecidableRel G.Adj] :
    DecidableRel (subdivision G).Adj := fun a b => by
  cases a <;> cases b <;> simp [subdivision, subAdj] <;> infer_instance

/-- 三角化图 T(G)：保留原边，并为每条边加一个与两端都相邻的顶点。 -/
abbrev triV (G : SimpleGraph α) : Type := α ⊕ G.edgeSet

noncomputable def triAdj (G : SimpleGraph α) : triV G → triV G → Prop
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inl u, Sum.inr e => u = e.1.out.1 ∨ u = e.1.out.2
  | Sum.inr e, Sum.inl u => u = e.1.out.1 ∨ u = e.1.out.2
  | Sum.inr e, Sum.inr f => False

noncomputable def triangulation (G : SimpleGraph α) : SimpleGraph (triV G) where
  Adj := triAdj G
  symm := ⟨fun a b h => by
    cases a with
    | inl u =>
      cases b with
      | inl v => exact @Std.Symm.symm α G.Adj G.symm u v h
      | inr e => exact h
    | inr e =>
      cases b with
      | inl v => exact h
      | inr f => exact h⟩
  loopless := ⟨fun a => by
    cases a with
    | inl u => exact @Std.Irrefl.irrefl α G.Adj G.loopless u
    | inr e => exact id⟩

noncomputable instance instDecidableRelTriangulation (G : SimpleGraph α) [DecidableRel G.Adj] :
    DecidableRel (triangulation G).Adj := fun a b => by
  cases a <;> cases b <;> simp [triangulation, triAdj] <;> infer_instance
/-- 迭代细分 S^k(G)：每条原边变成一条长度 2^k 的路径。 -/
abbrev iterSubV (G : SimpleGraph α) (k : ℕ) : Type := α ⊕ (G.edgeSet × Fin (2^k - 1))

noncomputable def iterSubAdj (G : SimpleGraph α) (k : ℕ) : iterSubV G k → iterSubV G k → Prop
  | Sum.inl u, Sum.inl v => False
  | Sum.inl u, Sum.inr p =>
      (p.2.val = 0 ∧ u = p.1.1.out.1) ∨ (p.2.val + 1 = 2^k - 1 ∧ u = p.1.1.out.2)
  | Sum.inr p, Sum.inl u =>
      (p.2.val = 0 ∧ u = p.1.1.out.1) ∨ (p.2.val + 1 = 2^k - 1 ∧ u = p.1.1.out.2)
  | Sum.inr p, Sum.inr q =>
      p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)

noncomputable def iterSubGraph (G : SimpleGraph α) (k : ℕ) : SimpleGraph (iterSubV G k) where
  Adj := iterSubAdj G k
  symm := ⟨fun a b h => by
    cases a with
    | inl u =>
      cases b with
      | inl v => exact h
      | inr q => exact h
    | inr p =>
      cases b with
      | inl v => exact h
      | inr q =>
        exact ⟨h.1.symm, h.2.elim (fun hh => Or.inr hh) (fun hh => Or.inl hh)⟩⟩
  loopless := ⟨fun a => by
    cases a with
    | inl u => exact id
    | inr p =>
      intro h
      have hh := h.2
      omega⟩

noncomputable instance instDecidableRelIterSub (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) :
    DecidableRel (iterSubGraph G k).Adj := fun a b => by
  cases a with
  | inl u =>
    cases b with
    | inl v => simp [iterSubGraph, iterSubAdj]; infer_instance
    | inr q => simp [iterSubGraph, iterSubAdj]; infer_instance
  | inr p =>
    cases b with
    | inl v => simp [iterSubGraph, iterSubAdj]; infer_instance
    | inr q => simp [iterSubGraph, iterSubAdj]; infer_instance
/-- 把顶点类型、有限性、可判定相等与图打包，用于逐层构造迭代三角化。 -/
structure GraphBundle where
  V : Type
  instF : Fintype V
  instD : DecidableEq V
  G : SimpleGraph V
  instA : DecidableRel G.Adj

instance (b : GraphBundle) : Fintype b.V := b.instF

instance (b : GraphBundle) : DecidableEq b.V := b.instD

instance (b : GraphBundle) : DecidableRel b.G.Adj := b.instA

noncomputable def iterTriBundle (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ → GraphBundle
  | 0 => ⟨α, inferInstance, inferInstance, G, inferInstance⟩
  | k + 1 =>
      let b := iterTriBundle G k
      ⟨triV b.G, inferInstance, inferInstance, triangulation b.G, inferInstance⟩

noncomputable def iterTriV (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : Type :=
  (iterTriBundle G k).V

noncomputable def iterTriGraph (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) :
    SimpleGraph (iterTriV G k) :=
  (iterTriBundle G k).G

noncomputable instance iterTriFintype (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) :
    Fintype (iterTriV G k) := (iterTriBundle G k).instF

noncomputable instance iterTriDecEq (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) :
    DecidableEq (iterTriV G k) := (iterTriBundle G k).instD

noncomputable instance iterTriDecRel (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) :
    DecidableRel (iterTriGraph G k).Adj := (iterTriBundle G k).instA

/-- 论文中的 n：顶点数，视为实数。 -/
def nReal (X : Type) [Fintype X] : ℝ := Fintype.card X

/-- 论文中的 m：边数，视为实数。 -/
def mReal (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ := G.edgeFinset.card
def claim_6 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj],
    G.Connected → 2 ≤ Fintype.card X →
      (∀ i j : X, resistance (triangulation G) (Sum.inl i) (Sum.inl j) =
        ((1 : ℝ) / 3) * resistance (subdivision G) (Sum.inl i) (Sum.inl j)) ∧
      (∀ (i : G.edgeSet) (j : X), resistance (triangulation G) (Sum.inr i) (Sum.inl j) =
        ((1 : ℝ) / 3) * resistance (subdivision G) (Sum.inr i) (Sum.inl j) + (1 : ℝ) / 3) ∧
      (∀ i j : G.edgeSet, i ≠ j → resistance (triangulation G) (Sum.inr i) (Sum.inr j) =
        ((1 : ℝ) / 3) * resistance (subdivision G) (Sum.inr i) (Sum.inr j) + (2 : ℝ) / 3)

def claim_10 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (G : SimpleGraph X) [DecidableRel G.Adj],
    G.Connected →
      kirchhoff (triangulation G) =
          ((1 : ℝ) / 3) * kirchhoff (subdivision G) + mReal G * (mReal G + nReal X - 1) / 3 ∧
      addKirchhoff (triangulation G) =
          ((1 : ℝ) / 2) * addKirchhoff (subdivision G) +
            (15 * (mReal G)^2 + (nReal X)^2 + 4 * mReal G * nReal X - 7 * mReal G - nReal X) / 6 ∧
      mulKirchhoff (triangulation G) =
          mulKirchhoff (subdivision G) + 4 * (mReal G)^2 - 2 * mReal G

end Audit.A7957
