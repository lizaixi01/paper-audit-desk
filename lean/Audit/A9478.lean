import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9478

-- ℓ_p 范数：对 x : Fin n → ℝ，‖x‖_p = (∑ |x_i|^p)^(1/p)
noncomputable def lpNorm1910 {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.rpow (∑ i, Real.rpow |x i| p) (1 / p)

-- 顶点度：从 [Fintype V] 导出 neighborSet 的 Fintype 实例
noncomputable def deg1910 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : ℕ :=
  letI : Fintype ↑(G.neighborSet v) := Fintype.ofFinite _
  G.degree v

-- 前缀和：非增序下排序后前 k 项之和
def prefixSum1910 {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, if i.val < k then x i else 0

-- 弱尾随 y ≺_w x（在 x、y 均非增非负的前提下）
def weakMajor1910 {n : ℕ} (y x : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, k ≤ n → prefixSum1910 k y ≤ prefixSum1910 k x

-- Lemma [Minkowski's inequality]（原文 Lem-Mink）
def claim_1 : Prop :=
  ∀ (n : ℕ) (p : ℝ) (x y : Fin n → ℝ),
    (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → p > 1 →
    lpNorm1910 p (fun i => x i + y i) ≤ lpNorm1910 p x + lpNorm1910 p y ∧
    ((¬ ∀ i, x i = 0) → (¬ ∀ i, y i = 0) →
      (lpNorm1910 p (fun i => x i + y i) = lpNorm1910 p x + lpNorm1910 p y ↔
        ∃ α : ℝ, α > 0 ∧ ∀ i, x i = α * y i))

-- Theorem na（原文 y ≺_w x ⇒ ‖y‖_p ≤ ‖x‖_p，等号 iff x = y）
def claim_2 : Prop :=
  ∀ (n : ℕ) (p : ℝ) (x y : Fin n → ℝ),
    (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
    Antitone x → Antitone y →
    weakMajor1910 y x → p > 1 →
    lpNorm1910 p y ≤ lpNorm1910 p x ∧
    (lpNorm1910 p y = lpNorm1910 p x ↔ x = y)

-- Lemma [Andrásfai–Erdős–Sós]（原文 lem6）
def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k n : ℕ),
    k ≥ 1 → Fintype.card V = n →
    (∀ (u : V) (c : G.Walk u u), c.IsCycle → Odd c.length → 2 * k + 1 ≤ c.length) →
    (∀ v : V, 2 * n < (2 * k + 1) * deg1910 G v) →
    G.IsBipartite

end Audit.A9478
