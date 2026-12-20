import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8624

open scoped SimpleGraph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

-- 一个环被诱导嵌入 G：顶点数为 n 的环，n 个顶点
-- 论文中 hole 是长度大于 3 的诱导环，长度即环的边数，等于顶点数 n

-- G 中所有长度大于 3 的诱导环都是偶环
def holeEven (G : SimpleGraph V) : Prop :=
  ∀ n : ℕ, 4 ≤ n → Nonempty (SimpleGraph.cycleGraph n ↪g G) → Even n

-- G 中所有长度大于 3 的诱导反环都是偶环
-- 反环定义为补图中的环，故用补图 Gᶜ 的诱导环刻画
def antiholeEven (G : SimpleGraph V) : Prop :=
  holeEven Gᶜ

-- Berge 图：每个环与反环长度均为偶
def isBerge (G : SimpleGraph V) : Prop :=
  holeEven G ∧ antiholeEven G

-- 完美图：每个诱导子图 H 的色数等于最大团大小
-- 诱导子图用顶点子集 s 上的 G.induce s 表示
def isPerfect (G : SimpleGraph V) : Prop :=
  ∀ s : Set V, (G.induce s).chromaticNumber = (G.induce s).cliqueNum

-- Theorem 1.1 (SPGC): 一个图是 Berge 当且仅当它是完美图
def claim_1 : Prop :=
  ∀ (G : SimpleGraph V), isBerge G ↔ isPerfect G

end Audit.A8624
