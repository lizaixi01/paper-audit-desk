import Mathlib

set_option autoImplicit false

namespace Audit.A2157

open Classical

/-- 度矩阵 D(G)：有限简单图在 Fin n 上的对角度矩阵。 -/
noncomputable def matDeg {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun v => (G.degree v : ℝ))

/-- 邻接矩阵 A(G)。 -/
noncomputable def matAdj {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  G.adjMatrix ℝ

/-- 无符号拉普拉斯矩阵 Q(G) = D(G) + A(G)。 -/
noncomputable def matQ {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  matDeg G + matAdj G

/-- 论文中的矩阵 A_alpha(G) = alpha D(G) + (1 - alpha) A(G)。 -/
noncomputable def matAα {n : ℕ} (G : SimpleGraph (Fin n)) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  α • matDeg G + (1 - α) • matAdj G

/-- 谱半径：特征多项式复根的模的上确界。 -/
noncomputable def spectralRadius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ μ : ℂ, (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ∧ r = ‖μ‖}

/-- 最大实特征值：特征多项式实根的上确界。 -/
noncomputable def largestEig {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {μ : ℝ | M.charpoly.IsRoot μ}

/-- 单位欧氏特征向量关系：各分量平方和为 1，且 M *ᵥ x = μ • x。 -/
def IsUnitEigenvector {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (x : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, x i ^ 2 = 1) ∧ Matrix.mulVec M x = μ • x

/-- 星图 K_{1, n-1}：Fin n 上以 0 为中心的星。 -/
def starGraph (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => u.val = 0 ∧ v.val ≠ 0)

/-- 删去边 uv 并加上边 uw 后得到的图；简单图不含自环。 -/
def swapEdge {n : ℕ} (G : SimpleGraph (Fin n)) (u v w : Fin n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun a b =>
    (G.Adj a b ∧ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) ∨ (a = u ∧ b = w))

/-- 广义 Bethe 树：k 层（k ≥ 2）的根树，同一层的顶点度数相同，
层由到根的距离给出，度数序列 d 按从叶到根的顺序编号，对应论文的 d_1, …, d_k。 -/
def IsGenBetheTree {n : ℕ} (T : SimpleGraph (Fin n)) (root : Fin n) (k : ℕ) (d : Fin k → ℕ) :
    Prop :=
  2 ≤ k ∧ T.IsTree ∧
    (∀ v : Fin n, T.dist root v < k) ∧
    (∃ v : Fin n, T.dist root v = k - 1) ∧
    (∀ v : Fin n, ∀ h : k - 1 - T.dist root v < k,
      T.degree v = d ⟨k - 1 - T.dist root v, h⟩)

/-- 第 k - j 层的顶点数，对应论文按逆序编号的 n_j。 -/
noncomputable def levelCount {n : ℕ} (T : SimpleGraph (Fin n)) (root : Fin n)
    (k : ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun v : Fin n => T.dist root v = k - 1 - j)).card

/-- 论文里递推定义的多项式 P_j，按 j : ℕ 编号。 -/
noncomputable def polyP (k : ℕ) (d : Fin k → ℕ) (m : ℕ → ℝ) (α : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X - Polynomial.C α
  | j + 2 =>
    let dj : ℝ := if h : j + 1 < k then (d ⟨j + 1, h⟩ : ℝ) else 0
    (Polynomial.X - Polynomial.C (α * dj)) * polyP k d m α (j + 1) -
      Polynomial.C ((1 - α) ^ 2 * m j) * polyP k d m α j

/-- 论文里定义的对称三对角矩阵 T_k 及其左上 j × j 主子式 T_j。 -/
noncomputable def tridiagT (k : ℕ) (d : Fin k → ℕ) (α : ℝ) (j : ℕ) : Matrix (Fin j) (Fin j) ℝ :=
  Matrix.of (fun r c : Fin j =>
    if r.val = c.val then
      if hr : r.val < k then α * (d ⟨r.val, hr⟩ : ℝ) else 0
    else if r.val + 1 = c.val then
      if hr2 : r.val + 1 < k then
        if r.val + 1 = k - 1 then (1 - α) * Real.sqrt (d ⟨r.val + 1, hr2⟩ : ℝ)
        else (1 - α) * Real.sqrt ((d ⟨r.val + 1, hr2⟩ : ℝ) - 1)
      else 0
    else if c.val + 1 = r.val then
      if hc2 : c.val + 1 < k then
        if c.val + 1 = k - 1 then (1 - α) * Real.sqrt (d ⟨c.val + 1, hc2⟩ : ℝ)
        else (1 - α) * Real.sqrt ((d ⟨c.val + 1, hc2⟩ : ℝ) - 1)
      else 0
    else 0)

/-- Bethe 树 B(d, k)：k 层（k ≥ 2），根度数为 d ≥ 1，
中间层顶点度数 d + 1，最外层顶点度数为 1。 -/
def IsBetheTree {n : ℕ} (T : SimpleGraph (Fin n)) (root : Fin n) (d k : ℕ) : Prop :=
  2 ≤ k ∧ 1 ≤ d ∧ T.IsTree ∧
    (∀ v : Fin n, T.dist root v < k) ∧
    (∃ v : Fin n, T.dist root v = k - 1) ∧
    T.degree root = d ∧
    (∀ v : Fin n, 0 < T.dist root v → T.dist root v < k - 1 → T.degree v = d + 1) ∧
    (∀ v : Fin n, T.dist root v = k - 1 → T.degree v = 1)

/-- Corollary 9 中 Bethe 树 B(d, k) 对应的三对角矩阵及其主子式。 -/
noncomputable def betheTridiag (d k : ℕ) (α : ℝ) (j : ℕ) : Matrix (Fin j) (Fin j) ℝ :=
  Matrix.of (fun r c : Fin j =>
    if r.val = c.val then
      if r.val = 0 then α
      else if r.val + 1 = k then α * (d : ℝ)
      else α * ((d : ℝ) + 1)
    else if r.val + 1 = c.val ∨ c.val + 1 = r.val then
      (1 - α) * Real.sqrt (d : ℝ)
    else 0)

/-- Theorem 1：最大度为 Δ 的树 T，A_alpha 谱半径的严格上界
（照印刷版：原文没有阶数假设，也没有排除 Δ = 0 与 Δ = 1）。 -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)) (α : ℝ),
    T.IsTree → 0 ≤ α → α ≤ 1 →
    let Δ := T.maxDegree
    spectralRadius (matAα T α) < α * (Δ : ℝ) + 2 * (1 - α) * Real.sqrt ((Δ : ℝ) - 1)

/-- Theorem 2：阶为 n 的树的 A_alpha 谱半径上界，取等当且仅当 T 是星 K_{1, n-1}
（照印刷版：原文没有 n ≥ 2 的假设，也没有排除单点树）。 -/
def claim_2 : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)) (α : ℝ),
    T.IsTree → 0 ≤ α → α ≤ 1 →
    let rhs := (α * (n : ℝ) + Real.sqrt (α ^ 2 * (n : ℝ) ^ 2 + 4 * ((n : ℝ) - 1) * (1 - 2 * α))) / 2
    spectralRadius (matAα T α) ≤ rhs ∧
    (spectralRadius (matAα T α) = rhs ↔ Nonempty (T ≃g starGraph n))

/-- Theorem 3：阶为 n 的连通图的 A_alpha 谱半径不小于路 P_n 的，取等当且仅当 G 与 P_n 同构。 -/
def claim_3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (α : ℝ),
    1 ≤ n → G.Connected → 0 ≤ α → α ≤ 1 →
    spectralRadius (matAα (SimpleGraph.pathGraph n) α) ≤ spectralRadius (matAα G α) ∧
    (spectralRadius (matAα G α) = spectralRadius (matAα (SimpleGraph.pathGraph n) α) ↔
      Nonempty (G ≃g SimpleGraph.pathGraph n))

/-- Theorem 5：广义 Bethe 树 B_k 的 A_alpha 特征多项式按递推多项式 P_j 的乘积分解。 -/
def claim_4 : Prop :=
  ∀ (n k : ℕ) (T : SimpleGraph (Fin n)) (root : Fin n) (d : Fin k → ℕ) (α : ℝ),
    IsGenBetheTree T root k d → 0 ≤ α → α ≤ 1 →
    let m : ℕ → ℝ := fun j => (levelCount T root k j : ℝ) / (levelCount T root k (j + 1) : ℝ)
    (matAα T α).charpoly =
      polyP k d m α k * ∏ j ∈ Finset.range (k - 1),
        polyP k d m α (j + 1) ^ (levelCount T root k j - levelCount T root k (j + 1))

/-- Lemma 7：alpha 属于 [0, 1) 时三对角主子式 T_j 的特征多项式等于递推多项式 P_j。 -/
def claim_5 : Prop :=
  ∀ (n k : ℕ) (T : SimpleGraph (Fin n)) (root : Fin n) (d : Fin k → ℕ) (α : ℝ),
    IsGenBetheTree T root k d → 0 ≤ α → α < 1 →
    let m : ℕ → ℝ := fun j => (levelCount T root k j : ℝ) / (levelCount T root k (j + 1) : ℝ)
    ∀ j : Fin k, (tridiagT k d α (j.val + 1)).charpoly = polyP k d m α (j.val + 1)

/-- Theorem 8：照印刷版同时保留 (1) 的无权多重集并 Spec(T_1) ∪ ⋯ ∪ Spec(T_k)、
(2) 按 n_j − n_{j+1} 加权的谱分解，以及 (3) 最大特征值相等。 -/
def claim_6 : Prop :=
  ∀ (n k : ℕ) (T : SimpleGraph (Fin n)) (root : Fin n) (d : Fin k → ℕ) (α : ℝ),
    IsGenBetheTree T root k d → 0 ≤ α → α < 1 →
    ((matAα T α).charpoly.roots =
        ∑ j ∈ Finset.range k, (tridiagT k d α (j + 1)).charpoly.roots) ∧
    ((matAα T α).charpoly.roots =
        (tridiagT k d α k).charpoly.roots +
          ∑ j ∈ Finset.range (k - 1),
            (levelCount T root k j - levelCount T root k (j + 1)) •
              (tridiagT k d α (j + 1)).charpoly.roots) ∧
    largestEig (tridiagT k d α k) = largestEig (matAα T α)

/-- Corollary 9：照印刷版同时保留 (1) 的无权多重集并 Spec(T_1) ∪ ⋯ ∪ Spec(T_k)、
(2) 按 d^{k-j-1}(d − 1) 加权的谱分解，以及 (3) 最大特征值相等。 -/
def claim_7 : Prop :=
  ∀ (n d k : ℕ) (T : SimpleGraph (Fin n)) (root : Fin n) (α : ℝ),
    IsBetheTree T root d k → 0 ≤ α → α < 1 →
    ((matAα T α).charpoly.roots =
        ∑ j ∈ Finset.range k, (betheTridiag d k α (j + 1)).charpoly.roots) ∧
    ((matAα T α).charpoly.roots =
        (betheTridiag d k α k).charpoly.roots +
          ∑ j ∈ Finset.range (k - 1),
            (d ^ (k - 2 - j) * (d - 1)) • (betheTridiag d k α (j + 1)).charpoly.roots) ∧
    largestEig (betheTridiag d k α k) = largestEig (matAα T α)

/-- Proposition 10：照印刷版只假设 uv 是边、uw 不是边，不额外要求 u 与 w 不同。 -/
def claim_8 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (α : ℝ) (u v w : Fin n) (x : Fin n → ℝ),
    1 ≤ n → 0 ≤ α → α < 1 → G.Adj u v → ¬ G.Adj u w →
    let Aα := matAα G α
    let H := swapEdge G u v w
    let lam0 := largestEig Aα
    IsUnitEigenvector Aα lam0 x → 0 < x u →
    dotProduct x (Matrix.mulVec Aα x) ≤ dotProduct x (Matrix.mulVec (matAα H α) x) →
    lam0 < largestEig (matAα H α)

/-- Proposition 11：rho(A(G)) ≤ rho(A_alpha(G)) ≤ Δ 以及取等条件。 -/
def claim_9 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (α : ℝ),
    1 ≤ n → 0 ≤ α → α ≤ 1 →
    let Δ := G.maxDegree
    spectralRadius (matAdj G) ≤ spectralRadius (matAα G α) ∧
    spectralRadius (matAα G α) ≤ (Δ : ℝ) ∧
    (spectralRadius (matAα G α) = (Δ : ℝ) → α = 1 ∨ G.IsRegularOfDegree Δ)

/-- Proposition 12：A_alpha(P_n) 的非负单位特征向量的单调性与对称性。 -/
def claim_10 : Prop :=
  ∀ (n : ℕ) (α : ℝ) (x : Fin n → ℝ),
    1 ≤ n → 0 ≤ α → α < 1 →
    (∀ i : Fin n, 0 ≤ x i) →
    IsUnitEigenvector (matAα (SimpleGraph.pathGraph n) α)
      (spectralRadius (matAα (SimpleGraph.pathGraph n) α)) x →
    (∀ i : ℕ, ∀ h1 : i + 1 < (n + 1) / 2, ∀ h2 : i < n, ∀ h3 : i + 1 < n,
      x ⟨i, h2⟩ < x ⟨i + 1, h3⟩) ∧
    (Even n → ∀ h1 : n / 2 - 1 < n, ∀ h2 : n / 2 < n,
      x ⟨n / 2 - 1, h1⟩ = x ⟨n / 2, h2⟩)

/-- Proposition 13：A_alpha 谱半径的 Weyl 型上界与取等条件。 -/
def claim_11 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    1 ≤ n →
    let Δ := G.maxDegree
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 / 2 →
      spectralRadius (matAα G α) ≤
        α * spectralRadius (matQ G) + (1 - 2 * α) * spectralRadius (matAdj G) ∧
      (G.Connected → ¬ G.IsRegularOfDegree Δ →
        (spectralRadius (matAα G α) =
          α * spectralRadius (matQ G) + (1 - 2 * α) * spectralRadius (matAdj G) ↔
          α = 0 ∨ α = 1 / 2))) ∧
    (∀ α : ℝ, 1 / 2 ≤ α → α ≤ 1 →
      spectralRadius (matAα G α) ≤
        (1 - α) * spectralRadius (matQ G) + (2 * α - 1) * (Δ : ℝ) ∧
      (G.Connected → ¬ G.IsRegularOfDegree Δ →
        (spectralRadius (matAα G α) =
          (1 - α) * spectralRadius (matQ G) + (2 * α - 1) * (Δ : ℝ) ↔
          α = 1 / 2 ∨ α = 1)))

/-- Lemma 14：rho(A_alpha(G)) + rho(A_{1-alpha}(G)) ≥ rho(Q(G)) 及正则性条件。 -/
def claim_12 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (α : ℝ),
    1 ≤ n → 0 ≤ α → α ≤ 1 →
    spectralRadius (matQ G) ≤
      spectralRadius (matAα G α) + spectralRadius (matAα G (1 - α)) ∧
    (G.IsRegularOfDegree G.maxDegree →
      spectralRadius (matAα G α) + spectralRadius (matAα G (1 - α)) = spectralRadius (matQ G)) ∧
    (G.Connected → α ≠ 1 / 2 →
      spectralRadius (matAα G α) + spectralRadius (matAα G (1 - α)) = spectralRadius (matQ G) →
      G.IsRegularOfDegree G.maxDegree)

/-- Proposition 15：A_alpha 谱半径的 Weyl 型下界与取等条件。 -/
def claim_13 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    1 ≤ n →
    let Δ := G.maxDegree
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 / 2 →
      (1 - α) * spectralRadius (matQ G) + (2 * α - 1) * (Δ : ℝ) ≤
        spectralRadius (matAα G α) ∧
      (G.Connected → ¬ G.IsRegularOfDegree Δ →
        (spectralRadius (matAα G α) =
          (1 - α) * spectralRadius (matQ G) + (2 * α - 1) * (Δ : ℝ) ↔
          α = 1 / 2))) ∧
    (∀ α : ℝ, 1 / 2 ≤ α → α ≤ 1 →
      α * spectralRadius (matQ G) + (1 - 2 * α) * spectralRadius (matAdj G) ≤
        spectralRadius (matAα G α) ∧
      (G.Connected → ¬ G.IsRegularOfDegree Δ →
        (spectralRadius (matAα G α) =
          α * spectralRadius (matQ G) + (1 - 2 * α) * spectralRadius (matAdj G) ↔
          α = 1 / 2)))

/-- Corollary 16：路 P_n 的 A_alpha 谱半径的紧上界
（照印刷版：原文没有 n ≥ 3 的假设，也没有排除 n = 1 与 n = 2）。 -/
def claim_14 : Prop :=
  ∀ (n : ℕ) (α : ℝ),
    0 ≤ α → α ≤ 1 →
    let bound := if α < 1 / 2
      then 2 * α + 2 * (1 - α) * Real.cos (Real.pi / ((n : ℝ) + 1))
      else 2 * α + 2 * (1 - α) * Real.cos (Real.pi / (n : ℝ))
    spectralRadius (matAα (SimpleGraph.pathGraph n) α) ≤ bound ∧
    (spectralRadius (matAα (SimpleGraph.pathGraph n) α) = bound ↔
      α = 0 ∨ α = 1 / 2 ∨ α = 1)

/-- Corollary 17：路 P_n 的 A_alpha 谱半径的紧下界
（照印刷版：原文没有 n ≥ 3 的假设，也没有排除 n = 1 与 n = 2）。 -/
def claim_15 : Prop :=
  ∀ (n : ℕ) (α : ℝ),
    0 ≤ α → α ≤ 1 →
    let bound := if α ≤ 1 / 2
      then 2 * α + 2 * (1 - α) * Real.cos (Real.pi / (n : ℝ))
      else 2 * α + 2 * α * Real.cos (Real.pi / (n : ℝ)) -
        2 * (2 * α - 1) * Real.cos (Real.pi / ((n : ℝ) + 1))
    bound ≤ spectralRadius (matAα (SimpleGraph.pathGraph n) α) ∧
    (spectralRadius (matAα (SimpleGraph.pathGraph n) α) = bound ↔ α = 1 / 2)

/-- Proposition 18：Bethe 树 B(d, k) 的 A_alpha 谱半径上下界。 -/
def claim_16 : Prop :=
  ∀ (n d k : ℕ) (T : SimpleGraph (Fin n)) (root : Fin n) (α : ℝ),
    1 ≤ n → IsBetheTree T root d k → 0 ≤ α → α ≤ 1 →
    spectralRadius (matAα T α) ≤
      α * ((d : ℝ) + 1) + 2 * (1 - α) * Real.sqrt (d : ℝ) * Real.cos (Real.pi / ((k : ℝ) + 1)) ∧
    α * ((d : ℝ) + 1) + 2 * (1 - α) * Real.sqrt (d : ℝ) * Real.cos (Real.pi / (k : ℝ)) -
      20 * α * Real.sqrt (d : ℝ) / (k : ℝ) ^ 3 < spectralRadius (matAα T α)

/-! 下面给出印刷版命题的反例。 -/

/-- 二阶单位矩阵的谱半径。 -/
lemma spectralRadius_one2 : spectralRadius (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  unfold spectralRadius
  have he : {r : ℝ | ∃ μ : ℂ,
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ∧ r = ‖μ‖} = {1} := by
    ext r
    simp only [Matrix.charpoly_one, Fintype.card_fin, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_one, Polynomial.IsRoot, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sq_eq_zero_iff, sub_eq_zero,
      Set.mem_ofPred_eq, Set.mem_singleton_iff]
    simp
  rw [he, csSup_singleton]

/-- 一阶零矩阵的谱半径。 -/
lemma spectralRadius_zero1 : spectralRadius (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
  unfold spectralRadius
  have hc : Matrix.charpoly (0 : Matrix (Fin 1) (Fin 1) ℝ) = Polynomial.X := by
    rw [Matrix.charpoly_zero, Fintype.card_fin, pow_one]
  have he : {r : ℝ | ∃ μ : ℂ,
      ((0 : Matrix (Fin 1) (Fin 1) ℝ).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ∧ r = ‖μ‖} = {0} := by
    rw [hc, Polynomial.map_X]
    ext r
    simp only [Polynomial.IsRoot, Polynomial.eval_X, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨μ, hm, hr⟩
      rw [hr, hm]
      simp
    · intro hr
      refine ⟨0, by simp, ?_⟩
      rw [hr]
      simp
  rw [he, csSup_singleton]

/-- Theorem 1 的印刷版在两点树上不成立：最大度 Delta = 1、alpha = 1 时右端为 1，
而谱半径也是 1，严格不等号失败。 -/
theorem refute_claim_1 : ¬ claim_1 := by
  let : DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj := fun _ _ => Classical.propDecidable _
  have hp : SimpleGraph.pathGraph 2 = (⊤ : SimpleGraph (Fin 2)) := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj]
  have ht : (⊤ : SimpleGraph (Fin 2)).IsTree := by
    rw [← hp]
    exact SimpleGraph.isTree_pathGraph.mpr (by norm_num)
  have hd : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by
    intro v
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    fin_cases v
    · refine ⟨1, by simp, ?_⟩
      intro w hw
      fin_cases w <;> simp_all
    · refine ⟨0, by simp, ?_⟩
      intro w hw
      fin_cases w <;> simp_all
  have hD : (⊤ : SimpleGraph (Fin 2)).maxDegree = 1 :=
    SimpleGraph.IsRegularOfDegree.maxDegree_eq _ hd
  have hm : matAα (⊤ : SimpleGraph (Fin 2)) 1 = 1 := by
    simp only [matAα, one_smul, sub_self, zero_smul, add_zero]
    unfold matDeg
    rw [← Matrix.diagonal_one]
    congr 1
    funext v
    change ((⊤ : SimpleGraph (Fin 2)).degree v : ℝ) = 1
    rw [hd v]
    norm_num
  intro h
  have hb := h 2 (⊤ : SimpleGraph (Fin 2)) 1 ht (by norm_num) (by norm_num)
  simp [hm, spectralRadius_one2, hD] at hb

/-- Theorem 2 的印刷版在单点树上不成立：n = 1、alpha = 1 时右端为 1，
谱半径为 0，而该图正是印刷所说的星 K_{1,0}，取等的当且仅当失败。 -/
theorem refute_claim_2 : ¬ claim_2 := by
  let : DecidableRel (starGraph 1 : SimpleGraph (Fin 1)).Adj := fun _ _ => Classical.propDecidable _
  have hdeg : ∀ v : Fin 1, (starGraph 1 : SimpleGraph (Fin 1)).degree v = 0 := by
    intro v
    exact SimpleGraph.degree_eq_zero_of_subsingleton v
  have hm : matAα (starGraph 1) 1 = 0 := by
    simp only [matAα, one_smul, sub_self, zero_smul, add_zero]
    unfold matDeg
    rw [Matrix.diagonal_eq_zero]
    funext v
    change ((starGraph 1 : SimpleGraph (Fin 1)).degree v : ℝ) = 0
    rw [hdeg v]
    norm_num
  have ht : (starGraph 1).IsTree := SimpleGraph.IsTree.of_subsingleton
  intro h
  obtain ⟨_, hiff⟩ := h 1 (starGraph 1) 1 ht (by norm_num) (by norm_num)
  have heq := hiff.mpr ⟨SimpleGraph.Iso.refl⟩
  rw [hm, spectralRadius_zero1] at heq
  norm_num at heq

/-- 多项式 X^2 − 1 的根是 1 与 -1。 -/
lemma roots_X2 : ((Polynomial.X ^ 2 - 1 : Polynomial ℝ)).roots = {(1 : ℝ), (-1 : ℝ)} := by
  have hf : (Polynomial.X : Polynomial ℝ) ^ 2 - 1 =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) := by
    simp only [Polynomial.C_1]
    ring
  have hne : ((Polynomial.X - Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) : Polynomial ℝ) ≠ 0 := by
    intro hh
    have := congrArg (fun p : Polynomial ℝ => Polynomial.eval 0 p) hh
    norm_num at this
  rw [hf, Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, Polynomial.roots_X_add_C]
  simp

/-- X^2 − 1 的根按重数计有两个。 -/
lemma card_X2 : ((Polynomial.X ^ 2 - 1 : Polynomial ℝ)).roots.card = 2 := by
  rw [roots_X2]
  norm_num

/-- X 的根按重数计有一个。 -/
lemma card_X : ((Polynomial.X : Polynomial ℝ)).roots.card = 1 := by
  have hx : (Polynomial.X : Polynomial ℝ) = Polynomial.X - Polynomial.C 0 := by
    simp
  rw [hx, Polynomial.roots_X_sub_C]
  norm_num

/-- k = 2、度数序列全为 1、alpha = 0 时论文矩阵 T_1 的特征多项式。 -/
lemma charpoly_tridiag_1 :
    (tridiagT 2 (fun _ : Fin 2 => 1) (0 : ℝ) 1).charpoly = Polynomial.X := by
  rw [Matrix.charpoly, Matrix.det_fin_one]
  simp only [tridiagT, Matrix.of_apply, Matrix.diagonal_apply, Fin.val_zero]
  norm_num

lemma card_roots_tridiag_1 :
    (tridiagT 2 (fun _ : Fin 2 => 1) (0 : ℝ) 1).charpoly.roots.card = 1 := by
  rw [charpoly_tridiag_1, card_X]

/-- 同样参数下 T_2 的特征多项式。 -/
lemma charpoly_tridiag_2 :
    (tridiagT 2 (fun _ : Fin 2 => 1) (0 : ℝ) 2).charpoly = Polynomial.X ^ 2 - 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [tridiagT, Matrix.of_apply, Matrix.diagonal_apply, Fin.val_zero, Fin.val_one]
  norm_num
  ring

lemma card_roots_tridiag_2 :
    (tridiagT 2 (fun _ : Fin 2 => 1) (0 : ℝ) 2).charpoly.roots.card = 2 := by
  rw [charpoly_tridiag_2, card_X2]

/-- Corollary 9 中 B(1, 2) 的矩阵 S_1 的特征多项式。 -/
lemma charpoly_bethe_1 : (betheTridiag 1 2 (0 : ℝ) 1).charpoly = Polynomial.X := by
  rw [Matrix.charpoly, Matrix.det_fin_one]
  simp only [betheTridiag, Matrix.of_apply, Matrix.diagonal_apply, Fin.val_zero]
  norm_num

lemma card_roots_bethe_1 : (betheTridiag 1 2 (0 : ℝ) 1).charpoly.roots.card = 1 := by
  rw [charpoly_bethe_1, card_X]

/-- 同样参数下 S_2 的特征多项式。 -/
lemma charpoly_bethe_2 : (betheTridiag 1 2 (0 : ℝ) 2).charpoly = Polynomial.X ^ 2 - 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [betheTridiag, Matrix.of_apply, Matrix.diagonal_apply, Fin.val_zero, Fin.val_one]
  norm_num
  ring

lemma card_roots_bethe_2 : (betheTridiag 1 2 (0 : ℝ) 2).charpoly.roots.card = 2 := by
  rw [charpoly_bethe_2, card_X2]

/-- Theorem 8 的印刷 (1) 与 (2) 不能同时成立：按 (1) 的无权多重集并，
两点路 B_2 的谱应含 Spec(T_1) 与 Spec(T_2) 共三个元素，
而 A_alpha(B_2) 是二阶矩阵，谱只有两个元素。 -/
theorem refute_claim_6 : ¬ claim_6 := by
  let : DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj := fun _ _ => Classical.propDecidable _
  have hp : SimpleGraph.pathGraph 2 = (⊤ : SimpleGraph (Fin 2)) := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj]
  have ht : (⊤ : SimpleGraph (Fin 2)).IsTree := by
    rw [← hp]
    exact SimpleGraph.isTree_pathGraph.mpr (by norm_num)
  have hd : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by
    intro v
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    fin_cases v
    · refine ⟨1, by simp, ?_⟩
      intro w hw
      fin_cases w <;> simp_all
    · refine ⟨0, by simp, ?_⟩
      intro w hw
      fin_cases w <;> simp_all
  have hbethe : IsGenBetheTree (⊤ : SimpleGraph (Fin 2)) 0 2 (fun _ : Fin 2 => 1) := by
    refine ⟨by norm_num, ht, ?_, ?_, ?_⟩
    · intro v
      rw [SimpleGraph.dist_top]
      split <;> norm_num
    · refine ⟨1, ?_⟩
      rw [SimpleGraph.dist_top]
      simp
    · intro v _
      exact hd v
  intro h
  obtain ⟨h1, _, _⟩ := h 2 2 (⊤ : SimpleGraph (Fin 2)) 0 (fun _ : Fin 2 => 1) (0 : ℝ) hbethe
    (by norm_num) (by norm_num)
  have hcp : (matAα (⊤ : SimpleGraph (Fin 2)) (0 : ℝ)).charpoly = Polynomial.X ^ 2 - 1 := by
    simp only [matAα, matAdj, zero_smul, sub_zero, one_smul, add_zero, zero_add]
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj, Matrix.charmatrix_apply,
      Matrix.diagonal_apply]
    norm_num
    ring
  have hL : ((matAα (⊤ : SimpleGraph (Fin 2)) (0 : ℝ)).charpoly.roots).card = 2 := by
    rw [hcp, card_X2]
  have hsum : (∑ j ∈ Finset.range 2,
      (tridiagT 2 (fun _ : Fin 2 => 1) (0 : ℝ) (j + 1)).charpoly.roots) =
      (tridiagT 2 (fun _ : Fin 2 => 1) (0 : ℝ) 1).charpoly.roots +
        (tridiagT 2 (fun _ : Fin 2 => 1) (0 : ℝ) 2).charpoly.roots := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hR : (∑ j ∈ Finset.range 2,
      (tridiagT 2 (fun _ : Fin 2 => 1) (0 : ℝ) (j + 1)).charpoly.roots).card = 3 := by
    rw [hsum, Multiset.card_add, card_roots_tridiag_1, card_roots_tridiag_2]
  have hcard := congrArg Multiset.card h1
  rw [hL, hR] at hcard
  norm_num at hcard

/-- Corollary 9 的印刷 (1) 同样不成立：对 B(1, 2)，无权多重集并
Spec(S_1) ∪ Spec(S_2) 有三个元素，而 A_alpha(B(1, 2)) 的谱只有两个。 -/
theorem refute_claim_7 : ¬ claim_7 := by
  let : DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj := fun _ _ => Classical.propDecidable _
  have hp : SimpleGraph.pathGraph 2 = (⊤ : SimpleGraph (Fin 2)) := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj]
  have ht : (⊤ : SimpleGraph (Fin 2)).IsTree := by
    rw [← hp]
    exact SimpleGraph.isTree_pathGraph.mpr (by norm_num)
  have hd : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by
    intro v
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    fin_cases v
    · refine ⟨1, by simp, ?_⟩
      intro w hw
      fin_cases w <;> simp_all
    · refine ⟨0, by simp, ?_⟩
      intro w hw
      fin_cases w <;> simp_all
  have hbethe : IsBetheTree (⊤ : SimpleGraph (Fin 2)) 0 1 2 := by
    refine ⟨by norm_num, by norm_num, ht, ?_, ?_, hd 0, ?_, ?_⟩
    · intro v
      rw [SimpleGraph.dist_top]
      split <;> norm_num
    · refine ⟨1, ?_⟩
      rw [SimpleGraph.dist_top]
      simp
    · intro v h1 h2
      omega
    · intro v _
      exact hd v
  intro h
  obtain ⟨h1, _, _⟩ := h 2 1 2 (⊤ : SimpleGraph (Fin 2)) 0 (0 : ℝ) hbethe (by norm_num)
    (by norm_num)
  have hcp : (matAα (⊤ : SimpleGraph (Fin 2)) (0 : ℝ)).charpoly = Polynomial.X ^ 2 - 1 := by
    simp only [matAα, matAdj, zero_smul, sub_zero, one_smul, add_zero, zero_add]
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj, Matrix.charmatrix_apply,
      Matrix.diagonal_apply]
    norm_num
    ring
  have hL : ((matAα (⊤ : SimpleGraph (Fin 2)) (0 : ℝ)).charpoly.roots).card = 2 := by
    rw [hcp, card_X2]
  have hsum : (∑ j ∈ Finset.range 2,
      (betheTridiag 1 2 (0 : ℝ) (j + 1)).charpoly.roots) =
      (betheTridiag 1 2 (0 : ℝ) 1).charpoly.roots +
        (betheTridiag 1 2 (0 : ℝ) 2).charpoly.roots := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hR : (∑ j ∈ Finset.range 2,
      (betheTridiag 1 2 (0 : ℝ) (j + 1)).charpoly.roots).card = 3 := by
    rw [hsum, Multiset.card_add, card_roots_bethe_1, card_roots_bethe_2]
  have hcard := congrArg Multiset.card h1
  rw [hL, hR] at hcard
  norm_num at hcard

/-- 路 P_2 在 alpha = 1 时的 A_alpha 矩阵是单位矩阵。 -/
lemma path2_A1 : matAα (SimpleGraph.pathGraph 2) 1 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let : DecidableRel (SimpleGraph.pathGraph 2 : SimpleGraph (Fin 2)).Adj :=
    fun _ _ => Classical.propDecidable _
  have hd : ∀ v : Fin 2, (SimpleGraph.pathGraph 2 : SimpleGraph (Fin 2)).degree v = 1 := by
    intro v
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    fin_cases v
    · refine ⟨1, by simp [SimpleGraph.pathGraph_adj], ?_⟩
      intro w hw
      fin_cases w <;> simp_all [SimpleGraph.pathGraph_adj]
    · refine ⟨0, by simp [SimpleGraph.pathGraph_adj], ?_⟩
      intro w hw
      fin_cases w <;> simp_all [SimpleGraph.pathGraph_adj]
  simp only [matAα, one_smul, sub_self, zero_smul, add_zero]
  unfold matDeg
  rw [← Matrix.diagonal_one]
  congr 1
  funext v
  change ((SimpleGraph.pathGraph 2 : SimpleGraph (Fin 2)).degree v : ℝ) = 1
  rw [hd v]
  norm_num

/-- Corollary 16 的印刷版在 n = 2、alpha = 1 时取等的当且仅当失败：
右端为 2，而 A_1(P_2) = D(P_2) 的谱半径为 1。 -/
theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  obtain ⟨_, hiff⟩ := h 2 1 (by norm_num) (by norm_num)
  have heq := hiff.mpr (Or.inr (Or.inr rfl))
  rw [path2_A1, spectralRadius_one2] at heq
  norm_num at heq

/-- Corollary 17 的印刷版在 n = 2、alpha = 1 时取等的当且仅当失败：
右端为 2 − 2 cos(π/3) = 1，等于 A_1(P_2) 的谱半径 1，
但印刷声称只有 alpha = 1/2 才取等。 -/
theorem refute_claim_15 : ¬ claim_15 := by
  intro h
  obtain ⟨_, hiff⟩ := h 2 1 (by norm_num) (by norm_num)
  have heq : spectralRadius (matAα (SimpleGraph.pathGraph 2) 1) =
      (if (1 : ℝ) ≤ 1 / 2
        then 2 * 1 + 2 * (1 - 1) * Real.cos (Real.pi / (2 : ℝ))
        else 2 * 1 + 2 * 1 * Real.cos (Real.pi / (2 : ℝ)) -
          2 * (2 * 1 - 1) * Real.cos (Real.pi / ((2 : ℝ) + 1))) := by
    rw [path2_A1, spectralRadius_one2]
    norm_num [Real.cos_pi_div_two, Real.cos_pi_div_three]
  have hα := hiff.mp heq
  norm_num at hα

end Audit.A2157
