import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11539s2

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

-- [REPAIR] IMPLICIT_GUARD: 当向量各坐标全相等即最大值等于最小值时分母为零，此时量化结果恒为该常数值，将取最大值分支概率置零以避免除以零
noncomputable def sbProb {d : ℕ} (hd : 1 ≤ d) (v : Fin d → ℝ) (j : Fin d) : ℝ :=
  if vecMax hd v = vecMin hd v then 0
  else (v j - vecMin hd v) / (vecMax hd v - vecMin hd v)

-- 随机二值量化在给定私有随机比特下的量化向量
def sbQuantVec {d : ℕ} (hd : 1 ≤ d) (v : Fin d → ℝ) (bi : Fin d → Bool) : Fin d → ℝ :=
  fun j => if bi j then vecMax hd v else vecMin hd v

-- 单个客户端私有随机比特向量的联合概率质量
noncomputable def sbClientProb {d : ℕ} (hd : 1 ≤ d) (v : Fin d → ℝ) (bi : Fin d → Bool) : ℝ :=
  ∏ j : Fin d, if bi j then sbProb hd v j else 1 - sbProb hd v j

-- 随机二值量化协议在服务端对均值的估计量
noncomputable def sbEstMean {n d : ℕ} (hd : 1 ≤ d)
    (X : Fin n → Fin d → ℝ) (b : Fin n → Fin d → Bool) : Fin d → ℝ :=
  vecMean (fun i => sbQuantVec hd (X i) (b i))

-- [REPAIR] IMPLICIT_GUARD: 将协议实现显式刻画为确定性有限精度实数标量加随机比特串的独立通信协议，其中每个实数标量以固定比特数在范数区间上达到多项式精度
structure SBQuantImpl (n d : ℕ) (hd : 1 ≤ d) where
  realBits : ℕ
  scalarDec : ℝ → List Bool → ℝ
  scalar_precision :
    ∀ (N : ℝ), 0 ≤ N →
      ∀ x : ℝ, -N ≤ x ∧ x ≤ N →
        ∃ code : List Bool,
          code.length = realBits ∧
          |scalarDec N code - x| ≤ N / (((n : ℝ) * (d : ℝ)) ^ 3)
  clientScalars : Fin n → (Fin d → ℝ) → List ℝ
  scalars_bounded :
    ∀ (i : Fin n) (v : Fin d → ℝ) (s : ℝ),
      s ∈ clientScalars i v → |s| ≤ l2Norm v
  clientBits : Fin n → (Fin d → ℝ) → (Fin d → Bool) → List Bool
  serverDecode : (Fin n → List ℝ × List Bool) → (Fin d → ℝ)
  reproduces_sb :
    ∀ (X : Fin n → Fin d → ℝ) (b : Fin n → Fin d → Bool),
      serverDecode (fun i => (clientScalars i (X i), clientBits i (X i) (b i))) =
        sbEstMean hd X b

-- 第 i 个客户端在协议实现下发送的期望比特数
noncomputable def clientCommCost {n d : ℕ} (hd : 1 ≤ d)
    (π : SBQuantImpl n d hd) (i : Fin n) (Xi : Fin d → ℝ) : ℝ :=
  ∑ bi : Fin d → Bool,
    sbClientProb hd Xi bi *
      (((π.clientBits i Xi bi).length + (π.clientScalars i Xi).length * π.realBits : ℕ) : ℝ)

-- 所有客户端在协议实现下发送的总期望比特数
noncomputable def totalCommCost {n d : ℕ} (hd : 1 ≤ d)
    (π : SBQuantImpl n d hd) (X : Fin n → Fin d → ℝ) : ℝ :=
  ∑ i : Fin n, clientCommCost hd π i (X i)

-- [REPAIR] IMPLICIT_GUARD: 显式加入客户端数与维数至少为一的正整数约束，并将渐近对数阶在乘积为一处平滑为对数加一以覆盖全部正整数参数
def claim_1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n d : ℕ) (_hn : 1 ≤ n) (hd : 1 ≤ d),
      ∃ π : SBQuantImpl n d hd,
        (∀ (i : Fin n) (Xi : Fin d → ℝ),
          clientCommCost hd π i Xi ≤
            (d : ℝ) + C * (Real.log ((d : ℝ) * (n : ℝ)) + 1)) ∧
        (∀ (X : Fin n → Fin d → ℝ),
          totalCommCost hd π X ≤
            (n : ℝ) * ((d : ℝ) + C * (Real.log ((d : ℝ) * (n : ℝ)) + 1)))

end Audit.A11539s2
