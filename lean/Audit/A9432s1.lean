import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9432s1

open scoped Classical

-- 论文 1211.3128v1, Lemma 5.1 (RLL 单删除集刻画)：
-- 设 n,d ∈ ℕ，1 < d ≤ n。则 D_1(S_n(d,∞)) =
--   S_{n-1}(d,∞) ∪ S'_{n-1}(d,∞)。
-- S_n(d,∞)：长度 n 的二进制串，满足 (d,∞)-RLL 约束：
--   无相邻 1、首尾为 0-游程、每段 0-游程长度 ≥ d。
-- S'_{n-1}(d,∞)：长度 n-1，首尾 0-游程，恰有一对相邻 1 之间的
--   0-游程长度恰为 d-1，其余 0-游程长度 ≥ d（且无相邻 1）。
-- D_1(S)：S 中所有串的 1-删除集之并。

-- 二进制串用 List Bool 表示（false=0，true=1）。
-- w.splitOn true 给出被 1 分隔的各 0-游程（每段是纯 false 的列表）。

-- 各 0-游程长度列表。
def ZeroRuns (w : List Bool) : List ℕ :=
  (w.splitOn true).map List.length

-- 串 w 满足 (d,∞)-RLL 约束。
def IsRLL (d : ℕ) (w : List Bool) : Prop :=
  let zs := w.splitOn true
  zs.length ≥ 2 ∧
  (∀ seg ∈ zs, seg.length ≥ d) ∧
  (∀ seg ∈ zs.tail, seg.length ≥ 1)

-- S_n(d,∞)：长度 n 且满足 RLL 的二进制串集合。
def RLSet9432 (n d : ℕ) : Set (List Bool) :=
  {w | w.length = n ∧ IsRLL d w}

-- S'_{n-1}(d,∞)：长度 n-1，首尾 0-游程 ≥ d 且非空，中间各段 ≥ d，
-- 恰有一段长度 = d-1（对应恰一对相邻1之间有d-1个0）。
def SPrimeSet (n d : ℕ) : Set (List Bool) :=
  {w | w.length = n ∧
    (let zs := w.splitOn true
     zs.length ≥ 2 ∧
     (∀ seg ∈ zs, seg.length ≥ 1) ∧
     (zs.headD []).length ≥ d ∧
     (zs.reverse.headD []).length ≥ d ∧
     (∃ seg ∈ zs, seg.length = d - 1) ∧
     (∀ seg ∈ zs, seg.length = d - 1 ∨ seg.length ≥ d))}

-- 集合 S 的 1-删除集之并。
def DelUnion (S : Set (List Bool)) : Set (List Bool) :=
  {u | ∃ w ∈ S, ∃ i : Fin w.length, w.eraseIdx i = u}

def claim_1 : Prop :=
  ∀ n d : ℕ, 1 < d → d ≤ n →
    DelUnion (RLSet9432 n d) = RLSet9432 (n-1) d ∪ SPrimeSet (n-1) d

end Audit.A9432s1
