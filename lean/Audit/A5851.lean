import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5851

open scoped BigOperators Matrix

/-!
论文 0903.3131《Matrix Completion With Noise》的主结论形式化。
记号按论文第 2 节与第 4 节：核范数、谱范数、Frobenius 范数、
采样算子 P_Ω、切空间 T 及补 T⊥、对偶证书、SVD 奇异向量。
-/

-- ===== 论文第 2 节基础记号 =====

-- 把实矩阵看成欧氏空间之间的线性映射（用于取奇异值）
noncomputable def mcLin {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap ∘ₗ X.mulVecLin ∘ₗ
    (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap

-- 核范数 ‖X‖_* = 奇异值之和
noncomputable def mcNuclear {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (mcLin X).singularValues.sum (fun _ s => s)

-- 谱范数 ‖X‖ = 最大奇异值
noncomputable def mcSpectral {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (mcLin X).singularValues 0

-- Frobenius 内积 ⟨X,Y⟩ = trace(XᵀY) = Σ_ij X_ij Y_ij
def mcFrobInner {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, X i j * Y i j

-- Frobenius 范数平方 ‖X‖_F²
noncomputable def mcFrobSq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  mcFrobInner X X

-- 采样算子 P_Ω(X)：Ω 内保留、Ω 外置零
def mcSample {m n : ℕ} (Ω : Finset (Fin m × Fin n)) (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ := fun i j => if (i,j) ∈ Ω then X i j else 0

-- 均匀随机采样的样本空间：所有 card = k 的位置子集
def mcSampleSpace {m n : ℕ} (k : ℕ) : Finset (Finset (Fin m × Fin n)) :=
  (Finset.univ : Finset (Fin m × Fin n)).powersetCard k

-- ===== 论文第 4 节 SVD / T 空间记号 =====

-- 符号矩阵 E = Σ_k u_k v_kᵀ
noncomputable def mcSignMatrix {m n r : ℕ}
    (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => ∑ k, u k i * v k j

-- 切空间 T 上正交投影：P_T(X) = P_U X + X P_V − P_U X P_V
noncomputable def mcProjT {m n r : ℕ}
    (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j =>
    (∑ k, (∑ a, u k a * X a j) * u k i)
    + (∑ k, (∑ b, X i b * v k b) * v k j)
    - (∑ k, ∑ l, (∑ a, ∑ b, u k a * X a b * v l b) * u k i * v l j)

-- P_{T⊥}(X) = X − P_T(X)
noncomputable def mcProjTperp {m n r : ℕ}
    (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => X i j - mcProjT u v X i j

-- X 属于切空间 T
def mcInT {m n r : ℕ} (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ)
    (X : Matrix (Fin m) (Fin n) ℝ) : Prop := mcProjT u v X = X

-- M 关于 u、v 有 SVD：存在非负奇异值 σ，M = Σ_k σ_k u_k v_kᵀ，且 u_k、v_k 正交单位
def mcSVDof {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ) : Prop :=
  ∃ σ : Fin r → ℝ,
    (∀ k, 0 ≤ σ k) ∧
    (∀ i j, M i j = ∑ k, σ k * u k i * v k j) ∧
    (∀ k l, (∑ i, u k i * u l i) = if k = l then 1 else 0) ∧
    (∀ k l, (∑ j, v k j * v l j) = if k = l then 1 else 0)

-- 有界性条件 (eq:bdd)：μB ≥ 1 且 |u_k(i)| ≤ √(μB/m)、|v_k(j)| ≤ √(μB/n)
def mcBounded {m n r : ℕ} (μB : ℝ)
    (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ) : Prop :=
  1 ≤ μB ∧
  (∀ k i, |u k i| ≤ Real.sqrt (μB / m)) ∧
  (∀ k j, |v k j| ≤ Real.sqrt (μB / n))

-- 凸规划 (eq:cvx2) 的唯一解：在 P_Ω(X)=P_Ω(M) 上 M 唯一最小化核范数
def mcUniqueMin {m n : ℕ} (Ω : Finset (Fin m × Fin n))
    (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ X : Matrix (Fin m) (Fin n) ℝ, mcSample Ω X = mcSample Ω M → mcNuclear M ≤ mcNuclear X) ∧
  (∀ X : Matrix (Fin m) (Fin n) ℝ, mcSample Ω X = mcSample Ω M → mcNuclear X = mcNuclear M → X = M)

-- 对偶证书（论文 Definition）：Λ 支撑在 Ω 上、P_T(Λ)=E、‖P_{T⊥}(Λ)‖ ≤ 1
def mcDualCert {m n r : ℕ} (Ω : Finset (Fin m × Fin n))
    (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ)
    (Λ : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  mcSample Ω Λ = Λ ∧
  mcProjT u v Λ = mcSignMatrix u v ∧
  mcSpectral (mcProjTperp u v Λ) ≤ 1

-- 算子近等距在 T 上的内积形式：(p/2)‖X‖² ≤ ‖P_Ω X‖² ≤ (3p/2)‖X‖²（X ∈ T）
def mcNearIso {m n r : ℕ} (Ω : Finset (Fin m × Fin n))
    (u : Fin r → Fin m → ℝ) (v : Fin r → Fin n → ℝ) (p : ℝ) : Prop :=
  (∀ X : Matrix (Fin m) (Fin n) ℝ, mcInT u v X → mcSample Ω X = 0 → X = 0) ∧
  (∀ X : Matrix (Fin m) (Fin n) ℝ, mcInT u v X →
     (p / 2) * mcFrobSq X ≤ mcFrobSq (mcSample Ω X) ∧
     mcFrobSq (mcSample Ω X) ≤ (3 * p / 2) * mcFrobSq X)

-- ===== 主结论 =====

/- Theorem (teo:main1)：固定矩阵 M 秩 r=O(1)、满足有界性 (eq:bdd)，n=max(n1,n2)；
观测 m 个条目、位置均匀随机采样。存在正数值常数 C，若 m ≥ C μ_B⁴ n log²n，
则 M 以至少 1−n^{-3} 的概率是 (eq:cvx2) 的唯一解。
按印刷版写一般形式：对任意 n1,n2,r,M,μB 与满足 SVD＋有界性的 u,v，存在正常数 C，
对所有达下界的采样数 m，均匀样本空间中使 M 为唯一解的样本占比 ≥ 1−n^{-3}。 -/
def claim_1 : Prop :=
  ∀ (n1 n2 r m : ℕ) (M : Matrix (Fin n1) (Fin n2) ℝ) (μB : ℝ)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ),
    mcSVDof M u v → mcBounded μB u v → 0 < n1 → 0 < n2 →
    ∃ C : ℝ, 0 < C ∧
      let n := max n1 n2
      m ≥ C * μB^4 * n * (Real.log n)^2 →
      (by classical
        let SS := mcSampleSpace (m := n1) (n := n2) m
        exact ((SS.filter (fun Ω => mcUniqueMin Ω M)).card * n^3 ≥
          SS.card * (n^3 - 1)))

/- Theorem (teo:main2)：记号同 Theorem 1。存在数值常数 C，若 m ≥ C μ² n r log⁶n，
则 M 以至少 1−n^{-3} 的概率是 (eq:cvx2) 的唯一解。
μ 是论文 (A1)(A2) 的强非相干参数，这里以 u,v 满足 mcBounded μ 的一般前提表达。 -/
def claim_2 : Prop :=
  ∀ (n1 n2 r m : ℕ) (M : Matrix (Fin n1) (Fin n2) ℝ) (μ : ℝ)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ),
    mcSVDof M u v → mcBounded μ u v → 0 < n1 → 0 < n2 →
    ∃ C : ℝ, 0 < C ∧
      let n := max n1 n2
      m ≥ C * μ^2 * n * r * (Real.log n)^6 →
      (by classical
        let SS := mcSampleSpace (m := n1) (n := n2) m
        exact ((SS.filter (fun Ω => mcUniqueMin Ω M)).card * n^3 ≥
          SS.card * (n^3 - 1)))

/- Lemma (teo:useful)：设存在对偶证书 Λ，且 H 满足 P_Ω(H)=0。则
  ‖M+H‖_* ≥ ‖M‖_* − (1 − ‖P_{T⊥}(Λ)‖) ‖P_{T⊥}(H)‖_*。
照印刷版 lemma 陈述写减号；其证明末尾写成加号，疑为笔误（见 plain）。 -/
def claim_3 : Prop :=
  ∀ (n1 n2 r : ℕ) (Ω : Finset (Fin n1 × Fin n2))
    (M H Λ : Matrix (Fin n1) (Fin n2) ℝ)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ),
    mcSVDof M u v → mcDualCert Ω u v Λ → mcSample Ω H = 0 →
    mcNuclear (M + H) ≥ mcNuclear M - (1 - mcSpectral (mcProjTperp u v Λ)) * mcNuclear (mcProjTperp u v H)

/- Lemma (teo:dual)：设存在对偶证书 Y 满足 ‖P_{T⊥}(Y)‖ < 1，且 P_Ω 在 T 上的限制单射。
则 M 是凸规划 (eq:cvx2) 的唯一解。 -/
def claim_4 : Prop :=
  ∀ (n1 n2 r : ℕ) (Ω : Finset (Fin n1 × Fin n2))
    (M : Matrix (Fin n1) (Fin n2) ℝ)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (Y : Matrix (Fin n1) (Fin n2) ℝ),
    mcSVDof M u v → mcDualCert Ω u v Y →
    mcSpectral (mcProjTperp u v Y) < 1 →
    (∀ H : Matrix (Fin n1) (Fin n2) ℝ, mcInT u v H → mcSample Ω H = 0 → H = 0) →
    mcUniqueMin Ω M

/- Theorem (teo:certificate)：在 Theorem 1 或 2 的假设下，存在满足 ‖P_{T⊥}(Λ)‖ ≤ 1/2 的
对偶证书；且若 p=m/(n1 n2)，P_T P_Ω P_T : T → T 单射并满足
(p/2) Id ⪯ P_T P_Ω P_T ⪯ (3p/2) Id。
这里以一般前提表达：M 有 SVD 且满足强非相干有界性、采样数达 Theorem 2 下界。 -/
def claim_5 : Prop :=
  ∀ (n1 n2 r m : ℕ) (M : Matrix (Fin n1) (Fin n2) ℝ) (μ : ℝ)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ),
    mcSVDof M u v → mcBounded μ u v → 0 < n1 → 0 < n2 →
    ∃ (C : ℝ) (Ω : Finset (Fin n1 × Fin n2)), 0 < C ∧ Ω.card = m ∧
      (let n := max n1 n2
       m ≥ C * μ^2 * n * r * (Real.log n)^6) →
      ∃ Λ : Matrix (Fin n1) (Fin n2) ℝ,
        mcDualCert Ω u v Λ ∧ mcSpectral (mcProjTperp u v Λ) ≤ (1/2 : ℝ) ∧
        let p : ℝ := (m : ℝ) / (n1 * n2 : ℝ)
        mcNearIso Ω u v p

/- Theorem (teo:stable)：沿用 Theorem certificate 的记号。设存在对偶证书 Λ 满足
‖P_{T⊥}(Λ)‖ ≤ 1/2 且 P_T P_Ω P_T ⪰ (p/2) Id。则
  ‖M − M̂‖_F ≤ 4 √(C_p min(n1,n2)/p) δ + 2δ，其中 C_p = 2+p，p=m/(n1n2)。
M̂ 是 (eq:lasso) 的解：minimize ‖X‖_* s.t. ‖P_Ω(X−Y)‖_F ≤ δ；M 本身可行。 -/
def claim_6 : Prop :=
  ∀ (n1 n2 r m : ℕ) (Ω : Finset (Fin n1 × Fin n2))
    (M Mhat Y Λ : Matrix (Fin n1) (Fin n2) ℝ)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (δ p : ℝ),
    0 < δ → 0 < p →
    Ω.card = m →
    mcSVDof M u v →
    mcDualCert Ω u v Λ →
    mcSpectral (mcProjTperp u v Λ) ≤ (1/2 : ℝ) →
    ((∀ X : Matrix (Fin n1) (Fin n2) ℝ, mcInT u v X →
        (p / 2) * mcFrobSq X ≤ mcFrobSq (mcSample Ω X)) ∧
     (∀ X : Matrix (Fin n1) (Fin n2) ℝ, mcInT u v X → mcSample Ω X = 0 → X = 0)) →
    -- M 与 M̂ 都可行，且 M̂ 最小化核范数
    mcFrobSq (mcSample Ω (M - Y)) ≤ δ^2 →
    mcFrobSq (mcSample Ω (Mhat - Y)) ≤ δ^2 →
    (∀ X : Matrix (Fin n1) (Fin n2) ℝ,
       mcFrobSq (mcSample Ω (X - Y)) ≤ δ^2 → mcNuclear Mhat ≤ mcNuclear X) →
    mcFrobSq (M - Mhat) ≤
      (4 * Real.sqrt (((2 + p) * min n1 n2 : ℝ) / p) * δ + 2 * δ)^2

end Audit.A5851
