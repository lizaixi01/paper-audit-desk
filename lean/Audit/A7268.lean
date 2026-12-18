import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7268

-- 论文 arXiv:2103.05995 的 Sombor 指数形式化：通用定义与分类引理。
-- 所有定义用 SimpleGraph 表示简单有限图，n 用 Fintype.card V 表示。

noncomputable def somborDeg {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  letI := Classical.decRel G.Adj
  G.degree v

noncomputable def somborEdgeNum {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  letI := Classical.decRel G.Adj
  G.edgeFinset.card

noncomputable def somborIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  letI := Classical.decRel G.Adj
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun a b => Real.sqrt ((G.degree a : ℝ) ^ 2 + (G.degree b : ℝ) ^ 2), by
    intro a b
    simp only [add_comm]⟩ e

noncomputable def somborRedIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  letI := Classical.decRel G.Adj
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun a b => Real.sqrt (((G.degree a : ℝ) - 1) ^ 2 + ((G.degree b : ℝ) - 1) ^ 2), by
    intro a b
    simp only [add_comm]⟩ e

noncomputable def somborEdgeMult {V : Type*} [Fintype V] (G : SimpleGraph V) (i j : ℕ) : ℕ :=
  letI := Classical.decRel G.Adj
  (G.edgeFinset.filter (fun e => Sym2.lift ⟨fun a b => if ({G.degree a, G.degree b} : Finset ℕ) = {i, j} then (1 : ℕ) else 0, by
    intro a b
    simp only
    rw [Finset.pair_comm]⟩ e = 1)).card

noncomputable def somborVertCount {V : Type*} [Fintype V] (G : SimpleGraph V) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => somborDeg G v = i)).card

noncomputable def somborMaxDeg {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (fun v => somborDeg G v)

noncomputable def somborChem {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ v, somborDeg G v ≤ 4

noncomputable def somborCT {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ somborChem G

noncomputable def somborCU {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ somborChem G ∧ somborEdgeNum G = Fintype.card V

noncomputable def somborCB {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ somborChem G ∧ somborEdgeNum G = Fintype.card V + 1

noncomputable def somborCTG {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ somborChem G ∧ somborEdgeNum G = Fintype.card V + 2

-- 表 2：CU_n 中 n_1 ≤ 2 的四个度分布类。
noncomputable def somborH1 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborVertCount G 4 = 0 ∧ somborVertCount G 3 = 0 ∧ somborVertCount G 2 = Fintype.card V ∧ somborVertCount G 1 = 0

noncomputable def somborH2 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborVertCount G 4 = 0 ∧ somborVertCount G 3 = 1 ∧ somborVertCount G 2 = Fintype.card V - 2 ∧ somborVertCount G 1 = 1

noncomputable def somborH3 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborVertCount G 4 = 1 ∧ somborVertCount G 3 = 0 ∧ somborVertCount G 2 = Fintype.card V - 3 ∧ somborVertCount G 1 = 2

noncomputable def somborH4 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborVertCount G 4 = 0 ∧ somborVertCount G 3 = 2 ∧ somborVertCount G 2 = Fintype.card V - 4 ∧ somborVertCount G 1 = 2

noncomputable def somborInTable2 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborH1 G ∨ somborH2 G ∨ somborH3 G ∨ somborH4 G

-- 表 4：CB_n 中 n_1 ≤ 1 的四个度分布类。
noncomputable def somborB1 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborVertCount G 4 = 1 ∧ somborVertCount G 3 = 0 ∧ somborVertCount G 2 = Fintype.card V - 1 ∧ somborVertCount G 1 = 0

noncomputable def somborB2 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborVertCount G 4 = 0 ∧ somborVertCount G 3 = 2 ∧ somborVertCount G 2 = Fintype.card V - 2 ∧ somborVertCount G 1 = 0

noncomputable def somborB3 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborVertCount G 4 = 1 ∧ somborVertCount G 3 = 1 ∧ somborVertCount G 2 = Fintype.card V - 3 ∧ somborVertCount G 1 = 1

noncomputable def somborB4 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborVertCount G 4 = 0 ∧ somborVertCount G 3 = 3 ∧ somborVertCount G 2 = Fintype.card V - 4 ∧ somborVertCount G 1 = 1

noncomputable def somborInTable4 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborB1 G ∨ somborB2 G ∨ somborB3 G ∨ somborB4 G

-- 表 6：CTG_n 中 n_1 ≤ 1 的六个度分布类。
noncomputable def somborE1 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborVertCount G 4 = 2 ∧ somborVertCount G 3 = 0 ∧ somborVertCount G 2 = Fintype.card V - 2 ∧ somborVertCount G 1 = 0

noncomputable def somborE2 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborVertCount G 4 = 1 ∧ somborVertCount G 3 = 2 ∧ somborVertCount G 2 = Fintype.card V - 3 ∧ somborVertCount G 1 = 0

noncomputable def somborE3 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborVertCount G 4 = 0 ∧ somborVertCount G 3 = 4 ∧ somborVertCount G 2 = Fintype.card V - 4 ∧ somborVertCount G 1 = 0

noncomputable def somborE4 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborVertCount G 4 = 2 ∧ somborVertCount G 3 = 1 ∧ somborVertCount G 2 = Fintype.card V - 4 ∧ somborVertCount G 1 = 1

noncomputable def somborE5 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborVertCount G 4 = 1 ∧ somborVertCount G 3 = 3 ∧ somborVertCount G 2 = Fintype.card V - 5 ∧ somborVertCount G 1 = 1

noncomputable def somborE6 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborVertCount G 4 = 0 ∧ somborVertCount G 3 = 5 ∧ somborVertCount G 2 = Fintype.card V - 6 ∧ somborVertCount G 1 = 1

noncomputable def somborInTable6 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborE1 G ∨ somborE2 G ∨ somborE3 G ∨ somborE4 G ∨ somborE5 G ∨ somborE6 G

-- Lemma 3.5（审计台清点列表记作 Theorem 3.5）：CU_n 中 n_1 ≤ 2 当且仅当度分布属于表 2。
noncomputable def claim_8 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (somborCU G ∧ somborVertCount G 1 ≤ 2) ↔ (somborCU G ∧ somborInTable2 G)

-- Lemma 3.8（清点列表记作 Theorem 3.8）：CB_n 中 n_1 ≤ 1 当且仅当度分布属于表 4。
noncomputable def claim_10 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (somborCB G ∧ somborVertCount G 1 ≤ 1) ↔ (somborCB G ∧ somborInTable4 G)

-- Lemma 3.11（清点列表记作 Theorem 3.11）：CTG_n 中 n_1 ≤ 1 当且仅当度分布属于表 6。
noncomputable def claim_12 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (somborCTG G ∧ somborVertCount G 1 ≤ 1) ↔ (somborCTG G ∧ somborInTable6 G)

-- 论文第 3 节的两个特殊类。
-- Φ(n)：树，度分布 (4^1, 2^(n-5), 1^4)，且 m12 = m24 = 4，m14 = 0，m22 = n-9。
noncomputable def somborPhi {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborCT G ∧ somborVertCount G 4 = 1 ∧ somborVertCount G 2 = Fintype.card V - 5 ∧
  somborVertCount G 1 = 4 ∧ somborEdgeMult G 1 2 = 4 ∧ somborEdgeMult G 2 4 = 4 ∧
  somborEdgeMult G 1 4 = 0 ∧ somborEdgeMult G 2 2 = Fintype.card V - 9

-- Ω(n)：树，度分布 (3^3, 2^(n-8), 1^5)，且 m12 = m23 = 5，m13 = 0，m33 = 2，m22 = n-13。
noncomputable def somborOmega {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborCT G ∧ somborVertCount G 3 = 3 ∧ somborVertCount G 2 = Fintype.card V - 8 ∧
  somborVertCount G 1 = 5 ∧ somborEdgeMult G 1 2 = 5 ∧ somborEdgeMult G 2 3 = 5 ∧
  somborEdgeMult G 1 3 = 0 ∧ somborEdgeMult G 3 3 = 2 ∧ somborEdgeMult G 2 2 = Fintype.card V - 13

-- 表 1 的一行：化学树、Δ ≤ 3、n_3 ≤ 2，且 m33、m23、m12、m13、m22 依次为 a、b、c、d、n-e。
noncomputable def somborAClass {V : Type*} [Fintype V] (G : SimpleGraph V) (a b c d e : ℕ) : Prop :=
  somborCT G ∧ somborMaxDeg G ≤ 3 ∧ somborVertCount G 3 ≤ 2 ∧
  somborEdgeMult G 3 3 = a ∧ somborEdgeMult G 2 3 = b ∧ somborEdgeMult G 1 2 = c ∧
  somborEdgeMult G 1 3 = d ∧ somborEdgeMult G 2 2 = Fintype.card V - e

noncomputable def somborA1 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := somborAClass G 0 0 2 0 3
noncomputable def somborA2 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := somborAClass G 0 1 1 2 5
noncomputable def somborA3 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := somborAClass G 0 2 2 1 6
noncomputable def somborA4 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := somborAClass G 0 3 3 0 7
noncomputable def somborA5 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := somborAClass G 0 2 0 4 7
noncomputable def somborA6 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := somborAClass G 0 3 1 3 8
noncomputable def somborA7 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := somborAClass G 0 4 2 2 9
noncomputable def somborA8 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := somborAClass G 1 1 1 3 7
noncomputable def somborA9 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := somborAClass G 0 5 3 1 10
noncomputable def somborA10 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := somborAClass G 1 2 2 2 8
noncomputable def somborA11 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := somborAClass G 0 6 4 0 11
noncomputable def somborA12 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := somborAClass G 1 3 3 1 9
noncomputable def somborA13 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := somborAClass G 1 4 4 0 10

-- Theorem 3.1：T* 化学树、n ≥ 9、Δ = 4 且不在 Φ(n) 中，则 Φ(n) 中有 SO 与 SO_red 都更小的树。
noncomputable def claim_5 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    9 ≤ Fintype.card V → somborCT G → somborMaxDeg G = 4 → ¬ somborPhi G →
      ∃ (H : SimpleGraph V), somborPhi H ∧ somborIndex H < somborIndex G ∧
        somborRedIndex H < somborRedIndex G

-- Theorem 3.2：T* 化学树、n ≥ 13、Δ = 3、n_3 ≥ 3 且不在 Ω(n) 中，则 Ω(n) 中有 SO 与 SO_red 都更小的树。
noncomputable def claim_6 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    13 ≤ Fintype.card V → somborCT G → somborMaxDeg G = 3 → 3 ≤ somborVertCount G 3 → ¬ somborOmega G →
      ∃ (H : SimpleGraph V), somborOmega H ∧ somborIndex H < somborIndex G ∧
        somborRedIndex H < somborRedIndex G

-- 表 3 的 α 类（CU_n 的度分布 + 各 m_ij）。
noncomputable def somborAlpha1 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborCU G ∧ somborH1 G ∧ somborEdgeMult G 1 2 = 0 ∧ somborEdgeMult G 1 3 = 0 ∧
  somborEdgeMult G 1 4 = 0 ∧ somborEdgeMult G 2 3 = 0 ∧ somborEdgeMult G 2 4 = 0 ∧
  somborEdgeMult G 3 3 = 0 ∧ somborEdgeMult G 2 2 = Fintype.card V

noncomputable def somborAlpha2 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborCU G ∧ somborH2 G ∧ somborEdgeMult G 1 2 = 0 ∧ somborEdgeMult G 1 3 = 1 ∧
  somborEdgeMult G 1 4 = 0 ∧ somborEdgeMult G 2 3 = 2 ∧ somborEdgeMult G 2 4 = 0 ∧
  somborEdgeMult G 3 3 = 0 ∧ somborEdgeMult G 2 2 = Fintype.card V - 3

noncomputable def somborAlpha3 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborCU G ∧ somborH2 G ∧ somborEdgeMult G 1 2 = 1 ∧ somborEdgeMult G 1 3 = 0 ∧
  somborEdgeMult G 1 4 = 0 ∧ somborEdgeMult G 2 3 = 3 ∧ somborEdgeMult G 2 4 = 0 ∧
  somborEdgeMult G 3 3 = 0 ∧ somborEdgeMult G 2 2 = Fintype.card V - 4

noncomputable def somborAlpha9 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborCU G ∧ somborH4 G ∧ somborEdgeMult G 1 2 = 2 ∧ somborEdgeMult G 1 3 = 0 ∧
  somborEdgeMult G 1 4 = 0 ∧ somborEdgeMult G 2 3 = 4 ∧ somborEdgeMult G 2 4 = 0 ∧
  somborEdgeMult G 3 3 = 1 ∧ somborEdgeMult G 2 2 = Fintype.card V - 7

-- 表 5 的 β 类（CB_n 的度分布 + 各 m_ij）。
noncomputable def somborBeta2 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborCB G ∧ somborB2 G ∧ somborEdgeMult G 1 2 = 0 ∧ somborEdgeMult G 1 3 = 0 ∧
  somborEdgeMult G 1 4 = 0 ∧ somborEdgeMult G 2 3 = 4 ∧ somborEdgeMult G 2 4 = 0 ∧
  somborEdgeMult G 3 3 = 1 ∧ somborEdgeMult G 3 4 = 0 ∧ somborEdgeMult G 2 2 = Fintype.card V - 4

noncomputable def somborBeta3 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborCB G ∧ somborB2 G ∧ somborEdgeMult G 1 2 = 0 ∧ somborEdgeMult G 1 3 = 0 ∧
  somborEdgeMult G 1 4 = 0 ∧ somborEdgeMult G 2 3 = 6 ∧ somborEdgeMult G 2 4 = 0 ∧
  somborEdgeMult G 3 3 = 0 ∧ somborEdgeMult G 3 4 = 0 ∧ somborEdgeMult G 2 2 = Fintype.card V - 5

noncomputable def somborBeta9 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborCB G ∧ somborB4 G ∧ somborEdgeMult G 1 2 = 1 ∧ somborEdgeMult G 1 3 = 0 ∧
  somborEdgeMult G 1 4 = 0 ∧ somborEdgeMult G 2 3 = 3 ∧ somborEdgeMult G 2 4 = 0 ∧
  somborEdgeMult G 3 3 = 3 ∧ somborEdgeMult G 3 4 = 0 ∧ somborEdgeMult G 2 2 = Fintype.card V - 6

-- 表 7、表 8 的 γ 类（CTG_n 的度分布 + 各 m_ij）。
noncomputable def somborGamma9 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborCTG G ∧ somborE3 G ∧ somborEdgeMult G 1 2 = 0 ∧ somborEdgeMult G 1 3 = 0 ∧
  somborEdgeMult G 1 4 = 0 ∧ somborEdgeMult G 2 3 = 2 ∧ somborEdgeMult G 2 4 = 0 ∧
  somborEdgeMult G 3 3 = 5 ∧ somborEdgeMult G 3 4 = 0 ∧ somborEdgeMult G 4 4 = 0 ∧
  somborEdgeMult G 2 2 = Fintype.card V - 5

noncomputable def somborGamma10 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborCTG G ∧ somborE3 G ∧ somborEdgeMult G 1 2 = 0 ∧ somborEdgeMult G 1 3 = 0 ∧
  somborEdgeMult G 1 4 = 0 ∧ somborEdgeMult G 2 3 = 4 ∧ somborEdgeMult G 2 4 = 0 ∧
  somborEdgeMult G 3 3 = 4 ∧ somborEdgeMult G 3 4 = 0 ∧ somborEdgeMult G 4 4 = 0 ∧
  somborEdgeMult G 2 2 = Fintype.card V - 6

noncomputable def somborGamma11 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborCTG G ∧ somborE3 G ∧ somborEdgeMult G 1 2 = 0 ∧ somborEdgeMult G 1 3 = 0 ∧
  somborEdgeMult G 1 4 = 0 ∧ somborEdgeMult G 2 3 = 6 ∧ somborEdgeMult G 2 4 = 0 ∧
  somborEdgeMult G 3 3 = 3 ∧ somborEdgeMult G 3 4 = 0 ∧ somborEdgeMult G 4 4 = 0 ∧
  somborEdgeMult G 2 2 = Fintype.card V - 7

noncomputable def somborGamma12 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborCTG G ∧ somborE3 G ∧ somborEdgeMult G 1 2 = 0 ∧ somborEdgeMult G 1 3 = 0 ∧
  somborEdgeMult G 1 4 = 0 ∧ somborEdgeMult G 2 3 = 8 ∧ somborEdgeMult G 2 4 = 0 ∧
  somborEdgeMult G 3 3 = 2 ∧ somborEdgeMult G 3 4 = 0 ∧ somborEdgeMult G 4 4 = 0 ∧
  somborEdgeMult G 2 2 = Fintype.card V - 8

noncomputable def somborGamma13 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborCTG G ∧ somborE3 G ∧ somborEdgeMult G 1 2 = 0 ∧ somborEdgeMult G 1 3 = 0 ∧
  somborEdgeMult G 1 4 = 0 ∧ somborEdgeMult G 2 3 = 10 ∧ somborEdgeMult G 2 4 = 0 ∧
  somborEdgeMult G 3 3 = 1 ∧ somborEdgeMult G 3 4 = 0 ∧ somborEdgeMult G 4 4 = 0 ∧
  somborEdgeMult G 2 2 = Fintype.card V - 9

noncomputable def somborGamma14 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborCTG G ∧ somborE3 G ∧ somborEdgeMult G 1 2 = 0 ∧ somborEdgeMult G 1 3 = 0 ∧
  somborEdgeMult G 1 4 = 0 ∧ somborEdgeMult G 2 3 = 12 ∧ somborEdgeMult G 2 4 = 0 ∧
  somborEdgeMult G 3 3 = 0 ∧ somborEdgeMult G 3 4 = 0 ∧ somborEdgeMult G 4 4 = 0 ∧
  somborEdgeMult G 2 2 = Fintype.card V - 10

noncomputable def somborGamma65 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  somborCTG G ∧ somborE6 G ∧ somborEdgeMult G 1 2 = 1 ∧ somborEdgeMult G 1 3 = 0 ∧
  somborEdgeMult G 1 4 = 0 ∧ somborEdgeMult G 2 3 = 1 ∧ somborEdgeMult G 2 4 = 0 ∧
  somborEdgeMult G 3 3 = 7 ∧ somborEdgeMult G 3 4 = 0 ∧ somborEdgeMult G 4 4 = 0 ∧
  somborEdgeMult G 2 2 = Fintype.card V - 7

-- Theorem 3.4：n ≥ 13 时前 14 棵最小化学树的约化 Sombor 排序。
noncomputable def claim_7 : Prop :=
  ∀ (V : Type) [Fintype V] (G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G : SimpleGraph V),
    13 ≤ Fintype.card V →
    somborA1 G1 → somborA4 G2 → somborA3 G3 → somborA2 G4 → somborA13 G5 → somborA12 G6 →
    somborA11 G7 → somborA10 G8 → somborA9 G9 → somborA8 G10 → somborA7 G11 → somborA6 G12 →
    somborA5 G13 → somborOmega G14 → somborCT G →
    G ∉ ({G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14} : Set (SimpleGraph V)) →
    (somborRedIndex G1 < somborRedIndex G2 ∧ somborRedIndex G2 < somborRedIndex G3 ∧
     somborRedIndex G3 < somborRedIndex G4 ∧ somborRedIndex G4 < somborRedIndex G5 ∧
     somborRedIndex G5 < somborRedIndex G6 ∧ somborRedIndex G6 < somborRedIndex G7 ∧
     somborRedIndex G7 < somborRedIndex G8 ∧ somborRedIndex G8 < somborRedIndex G9 ∧
     somborRedIndex G9 < somborRedIndex G10 ∧ somborRedIndex G10 < somborRedIndex G11 ∧
     somborRedIndex G11 < somborRedIndex G12 ∧ somborRedIndex G12 < somborRedIndex G13 ∧
     somborRedIndex G13 < somborRedIndex G14 ∧ somborRedIndex G14 < somborRedIndex G)

-- Theorem 3.7：n ≥ 7 时前四个最小化学单圈图的约化 Sombor 排序。
noncomputable def claim_9 : Prop :=
  ∀ (V : Type) [Fintype V] (G1 G2 G3 G4 G : SimpleGraph V),
    7 ≤ Fintype.card V →
    somborAlpha1 G1 → somborAlpha3 G2 → somborAlpha2 G3 → somborAlpha9 G4 → somborCU G →
    G ∉ ({G1, G2, G3, G4} : Set (SimpleGraph V)) →
    (somborRedIndex G1 < somborRedIndex G2 ∧ somborRedIndex G2 < somborRedIndex G3 ∧
     somborRedIndex G3 < somborRedIndex G4 ∧ somborRedIndex G4 < somborRedIndex G)

-- Theorem 3.10：n ≥ 6 时前三个最小化学双圈图的约化 Sombor 排序。
noncomputable def claim_11 : Prop :=
  ∀ (V : Type) [Fintype V] (G1 G2 G3 G : SimpleGraph V),
    6 ≤ Fintype.card V →
    somborBeta2 G1 → somborBeta3 G2 → somborBeta9 G3 → somborCB G →
    G ∉ ({G1, G2, G3} : Set (SimpleGraph V)) →
    (somborRedIndex G1 < somborRedIndex G2 ∧ somborRedIndex G2 < somborRedIndex G3 ∧
     somborRedIndex G3 < somborRedIndex G)

-- Lemma 2.1 的构造：G0 与路径 P 的不交并，再在 u1（或 u4）与 v1 之间连一条边。
noncomputable def somborL21G1 {V W : Type*} (G0 : SimpleGraph V) (P : SimpleGraph W) (u1 : V) (v1 : W) :
    SimpleGraph (V ⊕ W) :=
  (G0 ⊕g P) ⊔ SimpleGraph.edge (Sum.inl u1) (Sum.inr v1)

noncomputable def somborL21G2 {V W : Type*} (G0 : SimpleGraph V) (P : SimpleGraph W) (u4 : V) (v1 : W) :
    SimpleGraph (V ⊕ W) :=
  (G0 ⊕g P) ⊔ SimpleGraph.edge (Sum.inl u4) (Sum.inr v1)

-- Lemma 2.1：G0 连通，u1、u2、u3、u4 度数分别为 1、2、3 或 4、1，u1u2 与 u3u4 是边，P 是路径并以 v1 为端点；
-- 把 P 接到 u1 上得 G1，改接到 u4 上得 G2，则 SO 与 SO_red 都严格变小。
noncomputable def claim_1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G0 : SimpleGraph V) (P : SimpleGraph W)
    (u1 u2 u3 u4 : V) (v1 : W),
    G0.Connected → P.IsTree → (∀ w, somborDeg P w ≤ 2) → somborDeg P v1 ≤ 1 →
    somborDeg G0 u1 = 1 → somborDeg G0 u2 = 2 →
    (somborDeg G0 u3 = 3 ∨ somborDeg G0 u3 = 4) → somborDeg G0 u4 = 1 →
    G0.Adj u1 u2 → G0.Adj u3 u4 → u1 ≠ u4 →
    somborIndex (somborL21G1 G0 P u1 v1) > somborIndex (somborL21G2 G0 P u4 v1) ∧
    somborRedIndex (somborL21G1 G0 P u1 v1) > somborRedIndex (somborL21G2 G0 P u4 v1)

-- 路径端点的辅助定义：Fin (k+1) 的首、末顶点。
def somborFirst (k : ℕ) : Fin (k+1) := ⟨0, Nat.succ_pos k⟩

def somborLast (k : ℕ) : Fin (k+1) := ⟨k, Nat.lt_succ_self k⟩

-- 两条路径与 G0 的不交并的顶点类型。
abbrev somborV2 (V : Type) (k l : ℕ) : Type := V ⊕ (Fin (k+1) ⊕ Fin (l+1))

def somborV2a {V : Type} {k l : ℕ} (x : V) : somborV2 V k l := Sum.inl x

def somborV2p {V : Type} {k l : ℕ} (i : Fin (k+1)) : somborV2 V k l := Sum.inr (Sum.inl i)

def somborV2q {V : Type} {k l : ℕ} (j : Fin (l+1)) : somborV2 V k l := Sum.inr (Sum.inr j)

noncomputable def somborBase2 {V : Type} (G0 : SimpleGraph V) (k l : ℕ) : SimpleGraph (somborV2 V k l) :=
  G0 ⊕g (SimpleGraph.pathGraph (k+1) ⊕g SimpleGraph.pathGraph (l+1))

-- Lemma 2.3 的 G1 与 G2。
noncomputable def somborL23G1 {V : Type} (G0 : SimpleGraph V) (x : V) (k l : ℕ) : SimpleGraph (somborV2 V k l) :=
  somborBase2 G0 k l ⊔ SimpleGraph.edge (somborV2p (somborFirst k)) (somborV2a x) ⊔
    SimpleGraph.edge (somborV2q (somborFirst l)) (somborV2a x)

noncomputable def somborL23G2 {V : Type} (G0 : SimpleGraph V) (x : V) (k l : ℕ) : SimpleGraph (somborV2 V k l) :=
  somborBase2 G0 k l ⊔ SimpleGraph.edge (somborV2q (somborFirst l)) (somborV2a x) ⊔
    SimpleGraph.edge (somborV2p (somborFirst k)) (somborV2q (somborLast l))

-- Lemma 2.3：G0 连通，x 的度数为 1 或 2，两条路径 P1、P2 都接到 x 上得 G1；
-- 把 P1 的接边改接到 P2 的末顶点上得 G2，则 SO 与 SO_red 都严格变小。
noncomputable def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V] (G0 : SimpleGraph V) (x : V) (k l : ℕ),
    G0.Connected → (somborDeg G0 x = 1 ∨ somborDeg G0 x = 2) →
    somborIndex (somborL23G1 G0 x k l) > somborIndex (somborL23G2 G0 x k l) ∧
    somborRedIndex (somborL23G1 G0 x k l) > somborRedIndex (somborL23G2 G0 x k l)

-- Lemma 2.4 的 G1 与 G2。
noncomputable def somborL24G1 {V : Type} (G0 : SimpleGraph V) (x y : V) (k l : ℕ) : SimpleGraph (somborV2 V k l) :=
  somborBase2 G0 k l ⊔ SimpleGraph.edge (somborV2p (somborFirst k)) (somborV2a x) ⊔
    SimpleGraph.edge (somborV2q (somborFirst l)) (somborV2a y)

noncomputable def somborL24G2 {V : Type} (G0 : SimpleGraph V) (_x y : V) (k l : ℕ) : SimpleGraph (somborV2 V k l) :=
  somborBase2 G0 k l ⊔ SimpleGraph.edge (somborV2q (somborFirst l)) (somborV2a y) ⊔
    SimpleGraph.edge (somborV2p (somborFirst k)) (somborV2q (somborLast l))

-- Lemma 2.4：G0 连通，x、y 的度数为 2 或 3，P1 接 x、P2 接 y 得 G1；
-- 把 P1 的接边改接到 P2 的末顶点上得 G2，则 SO 与 SO_red 都严格变小。
noncomputable def claim_4 : Prop :=
  ∀ (V : Type) [Fintype V] (G0 : SimpleGraph V) (x y : V) (k l : ℕ),
    G0.Connected → (somborDeg G0 x = 2 ∨ somborDeg G0 x = 3) →
    (somborDeg G0 y = 2 ∨ somborDeg G0 y = 3) →
    somborIndex (somborL24G1 G0 x y k l) > somborIndex (somborL24G2 G0 x y k l) ∧
    somborRedIndex (somborL24G1 G0 x y k l) > somborRedIndex (somborL24G2 G0 x y k l)

-- Lemma 2.2 的顶点类型：G0、G 与两条路径的不交并。
abbrev somborV4 (V0 VG : Type) (k l : ℕ) : Type := V0 ⊕ (VG ⊕ (Fin (k+1) ⊕ Fin (l+1)))

def somborV4a {V0 VG : Type} {k l : ℕ} (x : V0) : somborV4 V0 VG k l := Sum.inl x

def somborV4g {V0 VG : Type} {k l : ℕ} (y : VG) : somborV4 V0 VG k l := Sum.inr (Sum.inl y)

def somborV4p {V0 VG : Type} {k l : ℕ} (i : Fin (k+1)) : somborV4 V0 VG k l := Sum.inr (Sum.inr (Sum.inl i))

def somborV4q {V0 VG : Type} {k l : ℕ} (j : Fin (l+1)) : somborV4 V0 VG k l := Sum.inr (Sum.inr (Sum.inr j))

noncomputable def somborBase4 {V0 VG : Type} (G0 : SimpleGraph V0) (G : SimpleGraph VG) (k l : ℕ) :
    SimpleGraph (somborV4 V0 VG k l) :=
  G0 ⊕g (G ⊕g (SimpleGraph.pathGraph (k+1) ⊕g SimpleGraph.pathGraph (l+1)))

-- Lemma 2.2 的 G1 与 G2。
noncomputable def somborL22G1 {V0 VG : Type} (G0 : SimpleGraph V0) (G : SimpleGraph VG)
    (x : V0) (y : VG) (k l : ℕ) : SimpleGraph (somborV4 V0 VG k l) :=
  somborBase4 G0 G k l ⊔ SimpleGraph.edge (somborV4p (somborFirst k)) (somborV4a x) ⊔
    SimpleGraph.edge (somborV4q (somborFirst l)) (somborV4a x) ⊔
    SimpleGraph.edge (somborV4p (somborLast k)) (somborV4g y)

noncomputable def somborL22G2 {V0 VG : Type} (G0 : SimpleGraph V0) (G : SimpleGraph VG)
    (x : V0) (y : VG) (k l : ℕ) : SimpleGraph (somborV4 V0 VG k l) :=
  somborBase4 G0 G k l ⊔ SimpleGraph.edge (somborV4q (somborFirst l)) (somborV4a x) ⊔
    SimpleGraph.edge (somborV4a x) (somborV4g y) ⊔
    SimpleGraph.edge (somborV4p (somborFirst k)) (somborV4q (somborLast l))

-- Lemma 2.2：G0、G 连通，x 的度数为 1 或 2，y 的度数为 2 或 3，两条路径分别接 u1x、v1x、uky 得 G1；
-- 去掉 u1x、uky 并改连 xy、u1vl 得 G2，则 SO 与 SO_red 都严格变小。
noncomputable def claim_2 : Prop :=
  ∀ (V0 VG : Type) [Fintype V0] [Fintype VG] (G0 : SimpleGraph V0) (G : SimpleGraph VG)
    (x : V0) (y : VG) (k l : ℕ),
    G0.Connected → G.Connected →
    (somborDeg G0 x = 1 ∨ somborDeg G0 x = 2) →
    (somborDeg G y = 2 ∨ somborDeg G y = 3) →
    somborIndex (somborL22G1 G0 G x y k l) > somborIndex (somborL22G2 G0 G x y k l) ∧
    somborRedIndex (somborL22G1 G0 G x y k l) > somborRedIndex (somborL22G2 G0 G x y k l)

end Audit.A7268
