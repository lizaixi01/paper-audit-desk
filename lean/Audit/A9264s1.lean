import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9264s1

open scoped Classical

-- 论文 1211.3128v1, Lemma 3.2 (游程单调性)：
-- 设 q,n ∈ ℕ，x ∈ 𝔽_q^* 为字符串。对任意超序列 y ∈ I_1(x)，
-- 游程数满足 r(x) ≤ r(y)。
-- 其中 run 是极大的连续相同符号段，r(x) 为 run 的个数；
-- I_1(x) 是由 x 插入 1 个符号得到的超序列集合。

-- 字符串 x 的游程数：相邻符号发生变化的次数 + 1（空串为 0）。
def RunCount (q : ℕ) (x : List (Fin q)) : ℕ :=
  match x with
  | [] => 0
  | _ :: xs => 1 + (List.zip x xs).countP (fun p => p.1 != p.2)

-- y 是 x 插入 1 个符号所得的超序列 ⇔ 从 y 删除恰好 1 个符号可得到 x。
def OneInsert (q : ℕ) (x y : List (Fin q)) : Prop :=
  ∃ i : Fin y.length, y.eraseIdx i = x

def claim_1 : Prop :=
  ∀ (q n : ℕ) (x y : List (Fin q)),
    x.length = n → OneInsert q x y → RunCount q x ≤ RunCount q y

end Audit.A9264s1
