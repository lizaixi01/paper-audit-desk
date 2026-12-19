import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7503

open Filter
open scoped Topology

/-- Kneser 图的顶点集：n 元集的 r 元子集族。 -/
def kneserVerts (n r : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powersetCard r

/-- Kneser 图的边集：顶点族中两两不交的二元子族。 -/
def kneserEdges (n r : ℕ) : Finset (Finset (Finset (Fin n))) :=
  ((kneserVerts n r).powersetCard 2).filter (fun e => ∃ s ∈ e, ∃ t ∈ e, s ≠ t ∧ Disjoint s t)

/-- 族 A 在边集 S 的随机子图里独立（无边两端都在 A 内）。 -/
def indepIn {n : ℕ} (A : Finset (Finset (Fin n))) (S : Finset (Finset (Finset (Fin n)))) : Prop :=
  ∀ e ∈ S, ¬ e ⊆ A

/-- 临界概率 p_c(n,r)。 -/
noncomputable def pcFun (n r : ℕ) : ℝ :=
  (((r : ℝ) + 1) * Real.log (n : ℝ) - (r : ℝ) * Real.log (r : ℝ)) / (((n - 1).choose (r - 1) : ℕ) : ℝ)

/-- 星的大小 N = C(n-1, r-1)。 -/
def bigN (n r : ℕ) : ℕ := (n - 1).choose (r - 1)

/-- 族 A 中以 x 为元素的集合的个数 |A_x|。 -/
def starDeg {n : ℕ} (A : Finset (Finset (Fin n))) (x : Fin n) : ℕ :=
  (A.filter (fun s => x ∈ s)).card

/-- 族 A 的最大度 d(A) = max_x |A_x|。 -/
def maxDegFam {n : ℕ} (A : Finset (Finset (Fin n))) : ℕ :=
  Finset.univ.sup (fun x => starDeg A x)

/-- D_A：满足 |A_x|/N ≥ (log n)^(-2) 的 x 集合。 -/
noncomputable def DA (n r : ℕ) (A : Finset (Finset (Fin n))) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun x => Real.rpow (Real.log (n : ℝ)) (-2) ≤ (starDeg A x : ℝ) / (bigN n r : ℝ))

/-- 在 K_p(n,r) 中、固定 D 与 D 上星度的条件下，最大度恰为 N-i 且独立的族的期望个数。 -/
noncomputable def expectedIndepCount (n r : ℕ) (p ε : ℝ) (i : ℕ) (D : Finset (Fin n)) (d : Fin n → ℕ) : ℝ := by
  classical
  exact ∑ S ∈ (kneserEdges n r).powerset,
    p ^ S.card * (1 - p) ^ ((kneserEdges n r).card - S.card) *
      (((kneserVerts n r).powerset.filter (fun A =>
        indepIn A S ∧
        A.card = bigN n r ∧
        maxDegFam A = bigN n r - i ∧
        (∀ x : Fin n, (starDeg A x : ℝ) < (1 - ε / 2) * (bigN n r : ℝ) / ((r : ℝ) + 1)) ∧
        DA n r A = D ∧
        (∀ x ∈ D, starDeg A x = d x))).card : ℝ)

/-- Lemma 3.1：固定 D_A 与 x∈D 的 |A_x|，K_p 中最大度受限独立族期望数至多 (r/n)^((3/10+o(1))N)。
对每个亏量 i（最大度 N-i）分别断言；i 的范围取原文第 3 节求和号 i > (r+ε/2)N/(r+1)，
参照族 A 取 |A|=N、d(A) 严格小于 (1-ε/2)N/(r+1)，并带上原文 (ekr14-1-alphasum) 之后的 Σ_{x∈D}|A_x| ≤ 11N/10。
o(1) 读成对每个 δ>0 最终不超过 (r/n)^(3/10-δ) 次幂。 -/
def claim_1 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
  ∀ rseq : ℕ → ℕ,
    (∀ᶠ n in atTop, 2 ≤ rseq n ∧ ((rseq n : ℕ) : ℝ) ≤ Real.log ((n : ℕ) : ℝ) ∧ 2 ≤ n) →
  ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n in atTop,
      ∀ (A : Finset (Finset (Fin n))),
        A ⊆ kneserVerts n (rseq n) →
        A.card = bigN n (rseq n) →
        (∀ x : Fin n, (starDeg A x : ℝ) < (1 - ε / 2) * (bigN n (rseq n) : ℝ) / (((rseq n : ℕ) : ℝ) + 1)) →
        (∑ x ∈ DA n (rseq n) A, (starDeg A x : ℝ)) ≤ 11 * (bigN n (rseq n) : ℝ) / 10 →
        ∀ i : ℕ, 1 ≤ i → i ≤ bigN n (rseq n) →
          ((rseq n : ℝ) + ε / 2) * (bigN n (rseq n) : ℝ) / ((rseq n : ℝ) + 1) < (i : ℝ) →
          expectedIndepCount n (rseq n) ((1 + ε) * pcFun n (rseq n)) ε i (DA n (rseq n) A) (fun x => starDeg A x) ≤
            (((rseq n : ℝ) / ((n : ℕ) : ℝ)) ^ ((3 / 10 - δ) * (bigN n (rseq n) : ℝ)))

end Audit.A7503
