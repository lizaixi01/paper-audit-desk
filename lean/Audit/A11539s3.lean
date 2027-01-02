import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11539s3

-- 欧几里得二范数定义
noncomputable def l2Norm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin d, (v j) ^ 2)

-- 客户端向量经验均值定义
noncomputable def vecMean {n d : ℕ} (X : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  fun j => (1 / (n : ℝ)) * ∑ i : Fin n, X i j

-- 向量各坐标最大值定义，要求维数至少为一以保证指标集非空
def vecMax {d : ℕ} (hd : 1 ≤ d) (v : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ v

-- 向量各坐标最小值定义，要求维数至少为一以保证指标集非空
def vecMin {d : ℕ} (hd : 1 ≤ d) (v : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ v

-- [REPAIR] IMPLICIT_GUARD: 当向量各坐标全相等即最大值等于最小值时分母为零，此时量化输出恒等于该常数值，将取最大值分支概率置零以避免除以零
noncomputable def sbProb {d : ℕ} (hd : 1 ≤ d) (v : Fin d → ℝ) (j : Fin d) : ℝ :=
  if vecMax hd v = vecMin hd v then 0
  else (v j - vecMin hd v) / (vecMax hd v - vecMin hd v)

-- 随机二值量化在给定私有随机比特下的量化向量
def sbQuantVec {d : ℕ} (hd : 1 ≤ d) (v : Fin d → ℝ) (bi : Fin d → Bool) : Fin d → ℝ :=
  fun j => if bi j then vecMax hd v else vecMin hd v

-- 所有客户端独立私有随机比特矩阵的联合概率质量
noncomputable def sbOutcomeProb {n d : ℕ} (hd : 1 ≤ d)
    (X : Fin n → Fin d → ℝ) (b : Fin n → Fin d → Bool) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin d,
    if b i j then sbProb hd (X i) j else 1 - sbProb hd (X i) j

-- 随机二值量化协议在服务端对均值的估计量
noncomputable def sbEstMean {n d : ℕ} (hd : 1 ≤ d)
    (X : Fin n → Fin d → ℝ) (b : Fin n → Fin d → Bool) : Fin d → ℝ :=
  vecMean (fun i => sbQuantVec hd (X i) (b i))

-- 随机二值量化协议估计均值的均方误差定义
noncomputable def sbMSE {n d : ℕ} (hd : 1 ≤ d) (X : Fin n → Fin d → ℝ) : ℝ :=
  ∑ b : Fin n → Fin d → Bool,
    sbOutcomeProb hd X b * (l2Norm (sbEstMean hd X b - vecMean X)) ^ 2

-- [REPAIR] IMPLICIT_GUARD: 显式加入客户端数与维数至少为一的正整数约束，保证经验均值分母非零且坐标最大最小值指标集非空
def claim_1 : Prop :=
  ∀ (n d : ℕ) (_hn : 1 ≤ n) (hd : 1 ≤ d) (X : Fin n → Fin d → ℝ),
    sbMSE hd X =
      (1 / ((n : ℝ) ^ 2)) *
        ∑ i : Fin n, ∑ j : Fin d,
          (vecMax hd (X i) - X i j) * (X i j - vecMin hd (X i))

end Audit.A11539s3
