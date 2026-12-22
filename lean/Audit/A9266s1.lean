import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9266s1

open scoped Classical

-- 论文 1211.3128v1, Lemma 4.1 (Hirschberg-Regnier 单调性)：
-- 设 s ∈ ℕ。对任意 q 元字符串 x, y ∈ 𝔽_q^* 和任意符号 σ ∈ 𝔽_q，
-- 在 x 与 y 之间插入一个符号后，s-删除集的大小不减：
--     |D_s(xy)| ≤ |D_s(xσy)|。
-- 这里 D_s(w) 是从 w 中删除恰好 s 个符号所得的不同字符串（子列）构成的集合。

-- 字符串用 List (Fin q) 表示；xσy 记为 x ++ [σ] ++ y。

-- w 的所有长度恰为 m 的子列（删除符号后保序得到的子序列）集合，去重。
def SubseqOfLen (q m : ℕ) (w : List (Fin q)) : Finset (List (Fin q)) :=
  (w.sublists).toFinset.filter (fun u => u.length = m)

-- w 的 s-删除集：删除恰好 s 个符号，即长度恰为 |w| - s 的子列集合。
def Del9266 (q s : ℕ) (w : List (Fin q)) : Finset (List (Fin q)) :=
  SubseqOfLen q (w.length - s) w

def claim_1 : Prop :=
  ∀ (q s : ℕ) (x y : List (Fin q)) (σ : Fin q),
    (Del9266 q s (x ++ y)).card ≤ (Del9266 q s (x ++ [σ] ++ y)).card

end Audit.A9266s1
