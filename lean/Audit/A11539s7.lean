import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11539s7

-- 向量各坐标的最大值（要求维数至少为一）
def vecMax {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x

-- 向量各坐标的最小值（要求维数至少为一）
def vecMin {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x

-- 向量的二范数平方
def l2NormSq {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, (x j) ^ 2

-- 客户端向量组的经验均值
noncomputable def empMean {n d : ℕ} (X : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  fun j => ((1 : ℝ) / (n : ℝ)) * ∑ i : Fin n, X i j

-- 随机多级量化中第 r 个量化格点
noncomputable def quantLevel (vmin s : ℝ) (k r : ℕ) : ℝ :=
  vmin + ((r : ℝ) * s) / ((k : ℝ) - 1)

-- 给定向量 z（跨度为最大值减最小值）及坐标 j，在二元独立抽样选择 b 下的量化输出值
noncomputable def coordQuantVal {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (z : Fin d → ℝ)
    (j : Fin d) (b : Bool) : ℝ :=
  let vmin := vecMin hd z
  let vmax := vecMax hd z
  let s := vmax - vmin
  if s ≤ 0 then
    z j
  else
    let u := (z j - vmin) * ((k : ℝ) - 1) / s
    let r := min (k - 2) (Nat.floor u)
    if b then quantLevel vmin s k (r + 1) else quantLevel vmin s k r

-- 给定向量 z（跨度为最大值减最小值）及坐标 j，在二元独立抽样选择 b 下的概率权重
noncomputable def coordQuantProb {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (z : Fin d → ℝ)
    (j : Fin d) (b : Bool) : ℝ :=
  let vmin := vecMin hd z
  let vmax := vecMax hd z
  let s := vmax - vmin
  if s ≤ 0 then
    if b then 0 else 1
  else
    let u := (z j - vmin) * ((k : ℝ) - 1) / s
    let r := min (k - 2) (Nat.floor u)
    let br := quantLevel vmin s k r
    let br1 := quantLevel vmin s k (r + 1)
    let p := (z j - br) / (br1 - br)
    if b then p else 1 - p

-- 给定具体旋转矩阵实现 Rmat 时，随机旋转多级量化协议对私有量化随机性求期望后的条件均方误差
noncomputable def condMseSrk {n d : ℕ} (hd : 1 ≤ d) (k : ℕ)
    (Rmat : Matrix (Fin d) (Fin d) ℝ) (X : Fin n → Fin d → ℝ) : ℝ :=
  let Z : Fin n → Fin d → ℝ := fun i => Rmat.mulVec (X i)
  let xbar := empMean X
  ∑ b : Fin n → Fin d → Bool,
    (∏ i : Fin n, ∏ j : Fin d, coordQuantProb hd k (Z i) j (b i j)) *
      (let Y : Fin n → Fin d → ℝ := fun i j => coordQuantVal hd k (Z i) j (b i j)
       let zhat : Fin d → ℝ := empMean Y
       let xhat : Fin d → ℝ := (Rmat⁻¹).mulVec zhat
       l2NormSq (fun j => xhat j - xbar j))

-- 随机旋转多级量化协议在公共随机正交矩阵与私有独立量化随机性下的总均方误差
noncomputable def mseSrk {n d : ℕ} {Ω : Type} [MeasurableSpace Ω] (hd : 1 ≤ d) (k : ℕ)
    (μ : MeasureTheory.Measure Ω) (R : Ω → Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → ℝ) : ℝ :=
  ∫ ω, condMseSrk hd k (R ω) X ∂μ

-- [REPAIR] IMPLICIT_GUARD: 显式加入客户端数与维数正整数约束（1 ≤ n, 1 ≤ d）、量化级数大于二（2 < k），以及随机旋转矩阵各分量的可测性与正交性条件（(R ω).transpose * R ω = 1）
def claim_1 : Prop :=
  ∀ (n d k : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hk : 2 < k)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (R : Ω → Matrix (Fin d) (Fin d) ℝ),
    (∀ a b : Fin d, Measurable (fun ω => R ω a b)) →
    (∀ ω : Ω, (R ω).transpose * R ω = 1) →
    ∀ (X : Fin n → Fin d → ℝ),
      mseSrk hd k μ R X ≤
        ((d : ℝ) / (2 * (n : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2)) *
          ∑ i : Fin n,
            ∫ ω,
              ((vecMax hd ((R ω).mulVec (X i))) ^ 2 +
                (vecMin hd ((R ω).mulVec (X i))) ^ 2) ∂μ

end Audit.A11539s7
