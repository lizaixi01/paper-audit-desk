import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11539s6

-- 向量各坐标的最大值（要求维数至少为一）
def vecMax {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x

-- 向量各坐标的最小值（要求维数至少为一）
def vecMin {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x

-- 向量的二范数平方
def l2NormSq {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, (x j) ^ 2

-- 随机多级量化中第 r 个量化格点的位置
noncomputable def quantLevel (xmin s : ℝ) (k r : ℕ) : ℝ :=
  xmin + ((r : ℝ) * s) / ((k : ℝ) - 1)

-- 给定单坐标值 x、最小值 xmin、跨度 s 与级数 k 时，所在区间左端索引与向上取整概率
noncomputable def coordQuantParam (xmin s : ℝ) (k : ℕ) (x : ℝ) : ℕ × ℝ :=
  if s ≤ 0 then
    (0, 0)
  else
    let u := (x - xmin) * ((k : ℝ) - 1) / s
    let r := min (k - 2) (Nat.floor u)
    let br := quantLevel xmin s k r
    let br1 := quantLevel xmin s k (r + 1)
    (r, (x - br) / (br1 - br))

-- 单坐标量化到指定离散箱索引 q 的概率
noncomputable def coordBinProb (xmin s : ℝ) (k : ℕ) (x : ℝ) (q : Fin k) : ℝ :=
  let param := coordQuantParam xmin s k x
  let r := param.1
  let p := param.2
  (if q.val = r + 1 then p else 0) + (if q.val = r then 1 - p else 0)

-- 客户端向量各坐标独立随机多级量化后得到离散箱索引向量的联合概率
noncomputable def clientBinVecProb {d k : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) (s : ℝ)
    (q : Fin d → Fin k) : ℝ :=
  ∏ j : Fin d, coordBinProb (vecMin hd x) s k (x j) (q j)

-- 随机多级量化协议的比特级通信实现结构（客户端编码器与服务端解码器）
structure SkProtocolImpl (n d k : ℕ) (N : ℝ) where
  encode : Fin n → (Fin d → ℝ) → ℝ → (Fin d → Fin k) → List Bool
  decode : Fin n → List Bool → ℝ × ℝ × (Fin d → Fin k)
  valid :
    ∀ (i : Fin n) (xi : Fin d → ℝ) (si : ℝ) (q : Fin d → Fin k) (hd : 1 ≤ d),
      Real.sqrt (l2NormSq xi) ≤ N →
      vecMax hd xi - vecMin hd xi ≤ si →
      si ≤ Real.sqrt 2 * N →
      let res := decode i (encode i xi si q)
      res.2.2 = q ∧
      |res.1 - vecMin hd xi| ≤ N / ((n : ℝ) * (d : ℝ)) ^ 3 ∧
      |res.2.1 - si| ≤ N / ((n : ℝ) * (d : ℝ)) ^ 3

-- 第 i 个客户端在该协议实现下的期望发送比特数
noncomputable def clientCommCost {n d k : ℕ} {N : ℝ} (hd : 1 ≤ d)
    (impl : SkProtocolImpl n d k N) (i : Fin n) (xi : Fin d → ℝ) (si : ℝ) : ℝ :=
  ∑ q : Fin d → Fin k,
    clientBinVecProb hd xi si q * ((impl.encode i xi si q).length : ℝ)

-- 所有客户端在该协议实现下的总期望发送比特数
noncomputable def totalCommCost {n d k : ℕ} {N : ℝ} (hd : 1 ≤ d)
    (impl : SkProtocolImpl n d k N) (X : Fin n → Fin d → ℝ) (s : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, clientCommCost hd impl i (X i) (s i)

-- [REPAIR] IMPLICIT_GUARD: 显式加入客户端数与维数正整数约束（1 ≤ n, 1 ≤ d）、量化级数大于二（2 < k）、底层向量最大二范数上界 N > 0 与跨度参数范围（X_i^max - X_i^min ≤ s_i ≤ √2 N）以按引理一证明实现精度 N/(nd)^3 的标量传输，并将第405行单客户端比特数中的对数笔误统一修正为以二为底的对数 ⌈log_2 k⌉，同时将 Õ(1) = O(log(dn)) 表述为 C * (log(d * n) + 1) 以覆盖 d = n = 1 的非退化常数比特项
def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n d k : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hk : 2 < k) (N : ℝ) (hN : 0 < N),
      ∃ impl : SkProtocolImpl n d k N,
        (∀ (i : Fin n) (xi : Fin d → ℝ) (si : ℝ),
          Real.sqrt (l2NormSq xi) ≤ N →
          vecMax hd xi - vecMin hd xi ≤ si →
          si ≤ Real.sqrt 2 * N →
          (∀ q : Fin d → Fin k,
            ((impl.encode i xi si q).length : ℝ) ≤
              (d : ℝ) * (Nat.ceil (Real.logb 2 (k : ℝ)) : ℝ) +
                C * (Real.log ((d : ℝ) * (n : ℝ)) + 1)) ∧
          clientCommCost hd impl i xi si ≤
            (d : ℝ) * (Nat.ceil (Real.logb 2 (k : ℝ)) : ℝ) +
              C * (Real.log ((d : ℝ) * (n : ℝ)) + 1)) ∧
        (∀ (X : Fin n → Fin d → ℝ) (s : Fin n → ℝ),
          (∀ i : Fin n, Real.sqrt (l2NormSq (X i)) ≤ N) →
          (∀ i : Fin n, vecMax hd (X i) - vecMin hd (X i) ≤ s i ∧ s i ≤ Real.sqrt 2 * N) →
          totalCommCost hd impl X s ≤
            (n : ℝ) * ((d : ℝ) * (Nat.ceil (Real.logb 2 (k : ℝ)) : ℝ) +
              C * (Real.log ((d : ℝ) * (n : ℝ)) + 1)))

end Audit.A11539s6
