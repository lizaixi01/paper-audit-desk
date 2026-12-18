import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7294

open scoped BigOperators

/-- 线性交叉八边形图的顶点：编号 0 到 6n+1，共 6n+2 个。 -/
def octagonVertices (n : Nat) : List Nat := List.range (6*n+2)

/-- 邻接关系：编号除以 2 为列号；相邻列的任意两顶点相连；列号为 3 的倍数时同列两顶点相连。 -/
def octagonAdj (i j : Nat) : Bool :=
  (i/2+1 == j/2) || (j/2+1 == i/2) || (i != j && i/2 == j/2 && i/2 % 3 == 0)

/-- 顶点 u 的度。 -/
def octagonDegree (n u : Nat) : Nat :=
  ((octagonVertices n).filter (octagonAdj u)).length

/-- 从 source 出发至多 steps 步能否到达 target。 -/
def reachOctagon (n source target : Nat) : Nat → Bool
  | 0 => source == target
  | steps+1 =>
    source == target || (octagonVertices n).any
      (fun w => octagonAdj source w && reachOctagon n w target steps)

/-- 图上最短路径长度。 -/
def octagonDistance (n u v : Nat) : Nat :=
  ((List.range (6*n+2)).find? (reachOctagon n u v)).getD (6*n+2)

/-- 无序顶点对上的距离和；weighted 为真时乘两端点的度。 -/
def totalDistance (n : Nat) (weighted : Bool) : Nat :=
  ((octagonVertices n).map (fun u =>
    (((octagonVertices n).filter (fun v => u < v)).map (fun v =>
      octagonDistance n u v *
        (if weighted then octagonDegree n u * octagonDegree n v else 1))).sum)).sum

/-- Wiener 指数 W(G)=sum_{i<j} d_ij。 -/
def wienerIndex (n : Nat) : Nat := totalDistance n false

/-- Gutman 指数 Gut(G)=sum_{i<j} d_i d_j d_ij。 -/
def gutmanIndex (n : Nat) : Nat := totalDistance n true

/-- 图的拉普拉斯矩阵 L=D-A。 -/
noncomputable def laplacianMatrix (n : Nat) : Matrix (Fin (6*n+2)) (Fin (6*n+2)) ℝ :=
  fun i j =>
    if i = j then (octagonDegree n i.val : ℝ)
    else if octagonAdj i.val j.val then (-1 : ℝ) else 0

/-- 归一化拉普拉斯矩阵。 -/
noncomputable def normalizedLaplacianMatrix (n : Nat) :
    Matrix (Fin (6*n+2)) (Fin (6*n+2)) ℝ :=
  fun i j =>
    if i = j then (1 : ℝ)
    else if octagonAdj i.val j.val then
      - (1 / Real.sqrt ((octagonDegree n i.val : ℝ) * (octagonDegree n j.val : ℝ)))
    else 0

/-- 拉普拉斯矩阵去掉顶点 0 所在行列后的主子矩阵。 -/
noncomputable def reducedLaplacian (n : Nat) :
    Matrix {i : Fin (6*n+2) // i ≠ 0} {i : Fin (6*n+2) // i ≠ 0} ℝ :=
  fun i j => laplacianMatrix n i.val j.val

/-- 顶点 u 与 v 的电压差向量（去掉顶点 0 的分量）。 -/
noncomputable def voltageDiff (n : Nat) (u v : Fin (6*n+2)) :
    {i : Fin (6*n+2) // i ≠ 0} → ℝ :=
  fun i => (if i.val = u then (1 : ℝ) else 0) - (if i.val = v then (1 : ℝ) else 0)

/-- 电阻距离：r_uv = (e_u-e_v)^T L0^{-1} (e_u-e_v)，L0 为去掉一个顶点后的拉普拉斯矩阵。 -/
noncomputable def resistanceDistance (n : Nat) (u v : Fin (6*n+2)) : ℝ :=
  dotProduct (voltageDiff n u v)
    (Matrix.mulVec ((reducedLaplacian n)⁻¹) (voltageDiff n u v))

/-- 在全部无序顶点对 u<v 上求和。 -/
noncomputable def pairSum (n : Nat) (f : Fin (6*n+2) → Fin (6*n+2) → ℝ) : ℝ :=
  ∑ u : Fin (6*n+2), ∑ v ∈ (Finset.univ.filter (fun v : Fin (6*n+2) => u < v)), f u v

/-- Kirchhoff 指数 Kf(G)=sum_{i<j} r_ij。 -/
noncomputable def kirchhoffIndex (n : Nat) : ℝ :=
  pairSum n (fun u v => resistanceDistance n u v)

/-- 乘法度-Kirchhoff 指数 Kf*(G)=sum_{i<j} d_i d_j r_ij。 -/
noncomputable def multiplicativeDegreeKirchhoffIndex (n : Nat) : ℝ :=
  pairSum n (fun u v =>
    (octagonDegree n u.val : ℝ) * (octagonDegree n v.val : ℝ) * resistanceDistance n u v)

/-- 边的集合，每条边只取一次。 -/
noncomputable def octagonEdgeFinset (n : Nat) : Finset (Fin (6*n+2) × Fin (6*n+2)) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ octagonAdj p.1.val p.2.val)

/-- 边集 S 连通 u 与 v。 -/
def connectedBy (n : Nat) (S : Finset (Fin (6*n+2) × Fin (6*n+2)))
    (u v : Fin (6*n+2)) : Prop :=
  Relation.ReflTransGen (fun a b => (a, b) ∈ S ∨ (b, a) ∈ S) u v

/-- S 是生成树：恰有 6n+1 条边且连通全部顶点。 -/
def isSpanningTree (n : Nat) (S : Finset (Fin (6*n+2) × Fin (6*n+2))) : Prop :=
  S.card = 6*n+1 ∧ ∀ u v : Fin (6*n+2), connectedBy n S u v

/-- 生成树的个数 tau(O_n)。 -/
noncomputable def spanningTreeCount (n : Nat) : Nat := by
  classical
  exact ((octagonEdgeFinset n).powerset.filter (fun S => isSpanningTree n S)).card

def octagonVertex (n : Nat) (c : Fin (3*n+1)) : Fin (6*n+2) :=
  ⟨2*c.val, by omega⟩

def octagonVertexOdd (n : Nat) (c : Fin (3*n+1)) : Fin (6*n+2) :=
  ⟨2*c.val+1, by omega⟩

/-- 分块矩阵 L_{V1V1}+L_{V1V2}（原文 (2.3) 与 (2.4) 的 A 块）。 -/
noncomputable def blockA (n : Nat) (M : Matrix (Fin (6*n+2)) (Fin (6*n+2)) ℝ) :
    Matrix (Fin (3*n+1)) (Fin (3*n+1)) ℝ :=
  fun c d => M (octagonVertex n c) (octagonVertex n d)
    + M (octagonVertex n c) (octagonVertexOdd n d)

/-- 分块矩阵 L_{V1V1}-L_{V1V2}（原文 (2.3) 与 (2.4) 的 S 块）。 -/
noncomputable def blockS (n : Nat) (M : Matrix (Fin (6*n+2)) (Fin (6*n+2)) ℝ) :
    Matrix (Fin (3*n+1)) (Fin (3*n+1)) ℝ :=
  fun c d => M (octagonVertex n c) (octagonVertex n d)
    - M (octagonVertex n c) (octagonVertexOdd n d)

noncomputable def laplacianBlockA (n : Nat) : Matrix (Fin (3*n+1)) (Fin (3*n+1)) ℝ :=
  blockA n (laplacianMatrix n)

noncomputable def laplacianBlockS (n : Nat) : Matrix (Fin (3*n+1)) (Fin (3*n+1)) ℝ :=
  blockS n (laplacianMatrix n)

noncomputable def normalizedLaplacianBlockA (n : Nat) :
    Matrix (Fin (3*n+1)) (Fin (3*n+1)) ℝ :=
  blockA n (normalizedLaplacianMatrix n)

noncomputable def normalizedLaplacianBlockS (n : Nat) :
    Matrix (Fin (3*n+1)) (Fin (3*n+1)) ℝ :=
  blockS n (normalizedLaplacianMatrix n)

/-- 特征多项式的根（含重数），即矩阵的特征值。 -/
noncomputable def characteristicRoots (k : Nat) (M : Matrix (Fin k) (Fin k) ℝ) : Multiset ℝ :=
  (Matrix.charpoly M).roots

/-- 去掉一个 0 特征值后，各特征值倒数的和。 -/
noncomputable def inverseSumNonzero (k : Nat) (M : Matrix (Fin k) (Fin k) ℝ) : ℝ := by
  classical
  exact (((characteristicRoots k M).erase 0).map (fun x => x⁻¹)).sum

/-- 各特征值倒数的和。 -/
noncomputable def inverseSum (k : Nat) (M : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ((characteristicRoots k M).map (fun x => x⁻¹)).sum

def claim_1 : Prop :=
  ∀ n : Nat, 1 ≤ n →
    kirchhoffIndex n = (27*(n:ℝ)^3 + 51*(n:ℝ)^2 + 26*(n:ℝ) + 4)/6

def claim_2 : Prop :=
  Filter.Tendsto (fun n : Nat => kirchhoffIndex n / (wienerIndex n : ℝ))
    Filter.atTop (nhds (1/4))

def claim_3 : Prop :=
  ∀ n : Nat, 1 ≤ n →
    multiplicativeDegreeKirchhoffIndex n =
      (507*(n:ℝ)^3 + 559*(n:ℝ)^2 + 204*(n:ℝ) + 8)/6

def claim_4 : Prop :=
  ∀ n : Nat, 1 ≤ n → spanningTreeCount n = 2^(8*n+2) * 3^(n-1)

def claim_5 : Prop :=
  Filter.Tendsto
    (fun n : Nat => multiplicativeDegreeKirchhoffIndex n / (gutmanIndex n : ℝ))
    Filter.atTop (nhds (1/4))

def claim_6 : Prop :=
  ∀ n : Nat, 1 ≤ n →
    kirchhoffIndex n = 2*(3*(n:ℝ)+1) *
      (inverseSumNonzero (3*n+1) (laplacianBlockA n)
        + inverseSum (3*n+1) (laplacianBlockS n))

def claim_7 : Prop :=
  ∀ n : Nat, 1 ≤ n →
    inverseSumNonzero (3*n+1) (laplacianBlockA n) = (n:ℝ)*(3*(n:ℝ)+2)/4

def claim_8 : Prop :=
  ∀ n : Nat, 1 ≤ n →
    multiplicativeDegreeKirchhoffIndex n = 2*(13*(n:ℝ)+1) *
      (inverseSumNonzero (3*n+1) (normalizedLaplacianBlockA n)
        + inverseSum (3*n+1) (normalizedLaplacianBlockS n))

def claim_9 : Prop :=
  ∀ n : Nat, 1 ≤ n →
    inverseSumNonzero (3*n+1) (normalizedLaplacianBlockA n) =
      (169*(n:ℝ)^3 + 39*(n:ℝ)^2 + 22*(n:ℝ))/(4*(13*(n:ℝ)+1))

end Audit.A7294
