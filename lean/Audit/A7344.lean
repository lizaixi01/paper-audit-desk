import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7344

open scoped BigOperators

-- 顶点在简单图中的度数
noncomputable def vertexDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact G.degree v

-- 图 G 的度序列恰为 D
def HasDegreeSequence {n : ℕ} (G : SimpleGraph (Fin n)) (D : Fin n → ℕ) : Prop :=
  ∀ v, vertexDegree G v = D v

-- 可实现的度序列：存在以 D 为度序列的简单图
def IsDegreeSequence {n : ℕ} (D : Fin n → ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), HasDegreeSequence G D

-- 图 H 的支撑顶点集
noncomputable def supportVerts {n : ℕ} (H : SimpleGraph (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => ∃ w, H.Adj v w)

-- 度数恰为 D 的全体简单图
noncomputable def graphsOf {n : ℕ} (D : Fin n → ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter (fun G => HasDegreeSequence G D)

-- 度数为 i 的顶点数 n_i
def degCount {n : ℕ} (D : Fin n → ℕ) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => D v = i)).card

-- 边数 m = (∑ 度数)/2
def numEdges {n : ℕ} (D : Fin n → ℕ) : ℕ :=
  (∑ v, D v) / 2

-- 最大度数
def maxDeg {n : ℕ} (D : Fin n → ℕ) : ℕ := Finset.univ.sup D

-- 事件概率：在度序列为 D 的均匀随机简单图上
noncomputable def eventProb {n : ℕ} (D : Fin n → ℕ) (E : SimpleGraph (Fin n) → Prop) : ℚ := by
  classical
  exact ((graphsOf D).filter E).card / (graphsOf D).card

-- 连通（预连通）概率
noncomputable def connProb {n : ℕ} (D : Fin n → ℕ) : ℚ :=
  eventProb D (fun G => G.Preconnected)

-- 不连通概率
noncomputable def discProb {n : ℕ} (D : Fin n → ℕ) : ℚ :=
  eventProb D (fun G => ¬ G.Preconnected)

-- 顶点 u 所在连通分支的边数（按有序相邻点对计数后除以 2）
noncomputable def compEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => G.Adj p.1 p.2 ∧ G.Reachable u p.1)).card / 2

-- 存在两个不同的连通分支，各有超过 k 条边
def twoBigComponents {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℝ) : Prop :=
  ∃ u v : Fin n, ¬ G.Reachable u v ∧ k < (compEdgeCount G u : ℝ) ∧ k < (compEdgeCount G v : ℝ)

-- 至少有 k 条边的两个不同分支
def twoBigComponentsGE {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℝ) : Prop :=
  ∃ u v : Fin n, ¬ G.Reachable u v ∧ k ≤ (compEdgeCount G u : ℝ) ∧ k ≤ (compEdgeCount G v : ℝ)

-- 定理 1.1 中的六个量
def uEdge {n : ℕ} (D : Fin n → ℕ) : ℚ :=
  (max ((degCount D 1 : ℚ) - 1) 0) ^ 2 / (numEdges D : ℚ)

def uDelta {n : ℕ} (D : Fin n → ℕ) : ℚ :=
  (max ((degCount D 2 : ℚ) - 2) 0) ^ 3 / (numEdges D : ℚ) ^ 3

def uDeltaPlusOne {n : ℕ} (D : Fin n → ℕ) : ℚ :=
  (degCount D 1 : ℚ) * (max ((degCount D 2 : ℚ) - 1) 0) ^ 2 * (degCount D 3 : ℚ) /
    (numEdges D : ℚ) ^ 4

def uK4e {n : ℕ} (D : Fin n → ℕ) : ℚ :=
  (max ((degCount D 2 : ℚ) - 1) 0) ^ 2 * (max ((degCount D 3 : ℚ) - 1) 0) ^ 2 /
    (numEdges D : ℚ) ^ 5

def uK4 {n : ℕ} (D : Fin n → ℕ) : ℚ :=
  (max ((degCount D 3 : ℚ) - 3) 0) ^ 4 / (numEdges D : ℚ) ^ 6

def uK5p {n : ℕ} (D : Fin n → ℕ) : ℚ :=
  (n : ℚ) / (numEdges D : ℚ) ^ 6

def uSum {n : ℕ} (D : Fin n → ℕ) : ℚ :=
  uEdge D + uDelta D + uDeltaPlusOne D + uK4e D + uK4 D + uK5p D

-- 定理 1.1：不连通概率是六个量之和的大 O
def claim_1 : Prop :=
  ∃ C : ℚ, 0 < C ∧ ∃ M : ℕ, 0 < M ∧
    ∀ (n : ℕ) (D : Fin n → ℕ), IsDegreeSequence D → (∀ v, 0 < D v) → M ≤ numEdges D →
      discProb D ≤ C * uSum D

-- 推论 1.2 第一句：n_1 = o(√m)、n_2 = o(m) 时以高概率连通
def connectedWhp : Prop :=
  ∀ (n : ℕ → ℕ) (D : ∀ t, Fin (n t) → ℕ),
    (∀ t, IsDegreeSequence (D t)) → (∀ t v, 0 < D t v) →
    Filter.Tendsto (fun t => (numEdges (D t) : ℝ)) Filter.atTop Filter.atTop →
    Filter.Tendsto (fun t => (degCount (D t) 1 : ℝ) / Real.sqrt (numEdges (D t)))
      Filter.atTop (nhds 0) →
    Filter.Tendsto (fun t => (degCount (D t) 2 : ℝ) / (numEdges (D t) : ℝ))
      Filter.atTop (nhds 0) →
    Filter.Tendsto (fun t => (connProb (D t) : ℝ)) Filter.atTop (nhds 1)

-- 推论 1.2 第二句：n_1 < 2、n_2 < 2 时不连通概率的界
def corollary12b : Prop :=
  ∃ C : ℚ, 0 < C ∧ ∃ M : ℕ, 0 < M ∧
    ∀ (n : ℕ) (D : Fin n → ℕ), IsDegreeSequence D → (∀ v, 0 < D v) → M ≤ numEdges D →
      degCount D 1 < 2 → degCount D 2 < 2 →
        discProb D ≤ C * (((degCount D 3 : ℚ) ^ 4 + (n : ℚ)) / (numEdges D : ℚ) ^ 6)

def claim_2 : Prop := connectedWhp ∧ corollary12b

-- 定理 1.3：超过一个含多于 4(log m)^4 条边的分支的概率是 o(m^{-6 log log m})
def claim_3 : Prop :=
  ∀ γ : ℝ, 0 < γ → ∀ (n : ℕ → ℕ) (D : ∀ t, Fin (n t) → ℕ),
    (∀ t, IsDegreeSequence (D t)) → (∀ t v, 0 < D t v) →
    Filter.Tendsto (fun t => (numEdges (D t) : ℝ)) Filter.atTop Filter.atTop →
    (∀ᶠ t in Filter.atTop, (degCount (D t) 1 : ℝ) ≤ (numEdges (D t) : ℝ) ^ (1 - γ)) →
    (∀ᶠ t in Filter.atTop, (degCount (D t) 2 : ℝ) ≤ (1000000 : ℝ)⁻¹ * (numEdges (D t) : ℝ)) →
    Filter.Tendsto
      (fun t => (eventProb (D t)
          (fun G => twoBigComponents G (4 * (Real.log (numEdges (D t))) ^ 4)) : ℝ) /
        (numEdges (D t) : ℝ) ^ (-6 * Real.log (Real.log (numEdges (D t)))))
      Filter.atTop (nhds 0)

-- 引理 3.1：两个各有 εm 条边的分支的概率上界
def claim_4 : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ) (D : Fin n → ℕ),
    IsDegreeSequence D → (∀ v, 0 < D v) → M ≤ numEdges D →
    (degCount D 1 : ℝ) ≤ (numEdges D : ℝ) / 1000000 →
    (degCount D 2 : ℝ) ≤ (numEdges D : ℝ) / 1000000 →
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
      (eventProb D (fun G => twoBigComponentsGE G (ε * (numEdges D : ℝ))) : ℝ) ≤
        (numEdges D : ℝ) ^ (-8 * Real.log (Real.log (numEdges D)))

-- 顶点 u 的度数至少 2 的邻居数
noncomputable def nonLeafNbhdCount {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : ℕ := by
  classical
  exact ((G.neighborFinset u).filter (fun w => 2 ≤ G.degree w)).card

-- 引理 3.2：u 的非叶邻居太少概率上界
def claim_5 : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ) (D : Fin n → ℕ),
    IsDegreeSequence D → (∀ v, 0 < D v) → M ≤ numEdges D →
    (degCount D 1 : ℝ) ≤ (n : ℝ) * (1 - 1 / Real.log (numEdges D)) →
    ∀ u : Fin n, 100 * (Real.log (numEdges D)) ^ 3 ≤ (D u : ℝ) →
      (eventProb D (fun G =>
          (nonLeafNbhdCount G u : ℝ) ≤ (D u : ℝ) / (2 * (Real.log (numEdges D)) ^ 2)) : ℝ) ≤
        (numEdges D : ℝ) ^ (-49 * Real.log (Real.log (numEdges D)))

-- 引理 3.3：两个大度顶点不连通的概率上界
def claim_6 : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ) (D : Fin n → ℕ),
    IsDegreeSequence D → (∀ v, 0 < D v) → M ≤ numEdges D →
    (degCount D 1 : ℝ) ≤ (n : ℝ) * (1 - Real.log (numEdges D)) →
    ∀ u v : Fin n, (Real.log (numEdges D)) ^ 4 ≤ (D u : ℝ) →
      (Real.log (numEdges D)) ^ 4 ≤ (D v : ℝ) →
      (numEdges D : ℝ) * (Real.log (numEdges D)) ^ 4 ≤ (D u : ℝ) * (D v : ℝ) →
        (eventProb D (fun G => ¬ G.Reachable u v) : ℝ) ≤
          (numEdges D : ℝ) ^ (-9 * Real.log (Real.log (numEdges D)))

-- 所有大度顶点在同一分支
def allHighSameComp {n : ℕ} (D : Fin n → ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v : Fin n,
    Real.sqrt (numEdges D) / (Real.log (numEdges D)) ^ 2 ≤ (D u : ℝ) →
    Real.sqrt (numEdges D) / (Real.log (numEdges D)) ^ 2 ≤ (D v : ℝ) → G.Reachable u v

-- 推论 3.4：大度顶点同分支，余事件概率 o(m^{-8 log log m})
def claim_7 : Prop :=
  ∀ (n : ℕ → ℕ) (D : ∀ t, Fin (n t) → ℕ),
    (∀ t, IsDegreeSequence (D t)) → (∀ t v, 0 < D t v) →
    Filter.Tendsto (fun t => (numEdges (D t) : ℝ)) Filter.atTop Filter.atTop →
    (∀ᶠ t in Filter.atTop,
      (degCount (D t) 1 : ℝ) ≤ (n t : ℝ) * (1 - Real.log (numEdges (D t)))) →
    (∀ᶠ t in Filter.atTop,
      Real.sqrt (numEdges (D t)) * (Real.log (numEdges (D t))) ^ 6 ≤ (maxDeg (D t) : ℝ)) →
    Filter.Tendsto
      (fun t => (eventProb (D t) (fun G => ¬ allHighSameComp (D t) G) : ℝ) /
        (numEdges (D t) : ℝ) ^ (-8 * Real.log (Real.log (numEdges (D t)))))
      Filter.atTop (nhds 0)

-- D*：最大的 d(n) 个度数之和（分层等价刻画：∑_t min(Δ, #{v : d(v) ≥ t})）
def Dstar {n : ℕ} (D : Fin n → ℕ) : ℕ :=
  ∑ t ∈ Finset.range (maxDeg D),
    min (maxDeg D) ((Finset.univ.filter (fun v => t + 1 ≤ D v)).card)

-- 引理 3.5：D* ≥ εm 且最大度数受限时，大度顶点同分支，余事件概率 o(m^{-8 log log m})
def claim_8 : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
    ∀ (n : ℕ → ℕ) (D : ∀ t, Fin (n t) → ℕ),
      (∀ t, IsDegreeSequence (D t)) → (∀ t v, 0 < D t v) →
      Filter.Tendsto (fun t => (numEdges (D t) : ℝ)) Filter.atTop Filter.atTop →
      (∀ᶠ t in Filter.atTop,
        (maxDeg (D t) : ℝ) ≤ Real.sqrt (numEdges (D t)) * (Real.log (numEdges (D t))) ^ 6) →
      (∀ᶠ t in Filter.atTop, ε * (numEdges (D t) : ℝ) ≤ (Dstar (D t) : ℝ)) →
      Filter.Tendsto
        (fun t => (eventProb (D t) (fun G => ¬ allHighSameComp (D t) G) : ℝ) /
          (numEdges (D t) : ℝ) ^ (-8 * Real.log (Real.log (numEdges (D t)))))
        Filter.atTop (nhds 0)

-- H 是 G 的子图，H 的支撑顶点不超过 8 个且它们在 G 中度数不超过 3
def subgraphCond {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  H ≤ G ∧ (supportVerts H).card ≤ 8 ∧ ∀ v, (∃ w, H.Adj v w) → vertexDegree G v ≤ 3

-- 条件概率 P(ij ∈ E(G) | H ⊆ G 且 H 的顶点在 G 中度数 ≤ 3)
noncomputable def condEdgeProb {n : ℕ} (D : Fin n → ℕ) (H : SimpleGraph (Fin n))
    (i j : Fin n) : ℚ := by
  classical
  exact ((graphsOf D).filter (fun G => subgraphCond G H ∧ G.Adj i j)).card /
    ((graphsOf D).filter (fun G => subgraphCond G H)).card

-- 推论 7.2：D* ≤ m/3 时给定小子图 H 的条件边概率是 Ω(1/m)
def claim_9 : Prop :=
  ∃ c : ℚ, 0 < c ∧ ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ) (D : Fin n → ℕ),
    IsDegreeSequence D → (∀ v, 0 < D v) → M ≤ numEdges D →
    (Dstar D : ℚ) ≤ (numEdges D : ℚ) / 3 →
    ∀ (H : SimpleGraph (Fin n)) (i j : Fin n),
      ¬ H.Adj i j →
      (supportVerts H).card ≤ 8 →
      (∃ G : SimpleGraph (Fin n), HasDegreeSequence G D ∧ subgraphCond G H) →
      vertexDegree H i < D i → D i < 10 →
      vertexDegree H j < D j → D j < 10 →
      c / (numEdges D : ℚ) ≤ condEdgeProb D H i j

end Audit.A7344
