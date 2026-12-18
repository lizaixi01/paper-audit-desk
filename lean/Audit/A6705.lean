import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6705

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

/-- 星的大小 N = C(n-1, r-1)。 -/
def bigN (n r : ℕ) : ℕ := (n - 1).choose (r - 1)

/-- 族 A 中以 x 为元素的集合的个数 |A_x|。 -/
def starDeg {n : ℕ} (A : Finset (Finset (Fin n))) (x : Fin n) : ℕ :=
  (A.filter (fun s => x ∈ s)).card

/-- 族 A 的最大度 d(A) = max_x |A_x|。 -/
def maxDegFam {n : ℕ} (A : Finset (Finset (Fin n))) : ℕ :=
  Finset.univ.sup (fun x => starDeg A x)

/-- Y：满足 |A| = N+1 且 d(A) = N 的独立族 A 的个数（即含整个星、大小 N+1 的独立族）。 -/
noncomputable def Ycount (n r : ℕ) (S : Finset (Finset (Finset (Fin n)))) : ℕ := by
  classical
  exact ((kneserVerts n r).powerset.filter (fun A =>
    indepIn A S ∧ A.card = bigN n r + 1 ∧ maxDegFam A = bigN n r)).card

/-- 随机子图 K_p(n,r) 取到边集 S 的概率 p^|S| (1-p)^(|E|-|S|)。 -/
noncomputable def edgeWeight (n r : ℕ) (p : ℝ) (S : Finset (Finset (Finset (Fin n)))) : ℝ :=
  p ^ S.card * (1 - p) ^ ((kneserEdges n r).card - S.card)

/-- 证明步：K_p(n,r) 的边集概率总和为 1。
对任意有限边集 E 与 p，Σ_{S⊆E} p^|S|(1-p)^(|E|-|S|) = 1（二项式定理）。 -/
def claim_1 : Prop :=
  ∀ (n r : ℕ) (p : ℝ), ∑ S ∈ (kneserEdges n r).powerset, edgeWeight n r p S = 1

/-- 证明步：Markov 不等式 P(Y>0) ≤ E[Y]（有限加权和形式，p∈[0,1] 时权重非负）。 -/
def claim_2 : Prop :=
  ∀ (n r : ℕ) (p : ℝ), p ∈ Set.Icc 0 1 →
    ∑ S ∈ (kneserEdges n r).powerset.filter (fun S => 0 < Ycount n r S), edgeWeight n r p S ≤
      ∑ S ∈ (kneserEdges n r).powerset, edgeWeight n r p S * (Ycount n r S : ℝ)

theorem binom_norm (α : Type) [DecidableEq α] (E : Finset α) (p : ℝ) :
    ∑ S ∈ E.powerset, p ^ S.card * (1 - p) ^ (E.card - S.card) = 1 := by
  induction E using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT hT2
      rw [Finset.mem_powerset] at hT
      rw [Finset.mem_image] at hT2
      obtain ⟨U, -, hU⟩ := hT2
      have haT : a ∈ T := by
        rw [← hU]
        exact Finset.mem_insert_self a U
      exact ha (hT haT)
    have hinj : ∀ S ∈ s.powerset, ∀ T ∈ s.powerset, insert a S = insert a T → S = T := by
      intro S hS T hT hEq
      rw [Finset.mem_powerset] at hS hT
      ext y
      constructor
      · intro hy
        have hy2 : y ∈ insert a T := by
          rw [← hEq]
          exact Finset.mem_insert_of_mem hy
        rw [Finset.mem_insert] at hy2
        rcases hy2 with rfl | h
        · exact absurd (hS hy) ha
        · exact h
      · intro hy
        have hy2 : y ∈ insert a S := by
          rw [hEq]
          exact Finset.mem_insert_of_mem hy
        rw [Finset.mem_insert] at hy2
        rcases hy2 with rfl | h
        · exact absurd (hT hy) ha
        · exact h
    have h1 : ∀ S ∈ s.powerset, p ^ S.card * (1 - p) ^ (s.card + 1 - S.card) =
        (1 - p) * (p ^ S.card * (1 - p) ^ (s.card - S.card)) := by
      intro S hS
      rw [Finset.mem_powerset] at hS
      have hk : S.card ≤ s.card := Finset.card_le_card hS
      have hexp : s.card + 1 - S.card = (s.card - S.card) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have h2 : ∀ S ∈ s.powerset,
        p ^ (insert a S).card * (1 - p) ^ (s.card + 1 - (insert a S).card) =
        p * (p ^ S.card * (1 - p) ^ (s.card - S.card)) := by
      intro S hS
      rw [Finset.mem_powerset] at hS
      have haS : a ∉ S := fun h => ha (hS h)
      have hk : S.card ≤ s.card := Finset.card_le_card hS
      rw [Finset.card_insert_of_notMem haS]
      have hexp : s.card + 1 - (S.card + 1) = s.card - S.card := by omega
      rw [hexp, pow_succ]
      ring
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.card_insert_of_notMem ha, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
      ← Finset.mul_sum, ← Finset.mul_sum, ih]
    ring

theorem prove_claim_1 : claim_1 := by
  intro n r p
  exact binom_norm _ _ _

theorem prove_claim_2 : claim_2 := by
  intro n r p hp
  have hw0 : 0 ≤ p := hp.1
  have hw1 : 0 ≤ 1 - p := by linarith [hp.2]
  have hnonneg : ∀ S ∈ (kneserEdges n r).powerset, 0 ≤ edgeWeight n r p S := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    exact mul_nonneg (pow_nonneg hw0 _) (pow_nonneg hw1 _)
  have h1 : ∑ S ∈ (kneserEdges n r).powerset.filter (fun S => 0 < Ycount n r S), edgeWeight n r p S ≤
      ∑ S ∈ (kneserEdges n r).powerset.filter (fun S => 0 < Ycount n r S), edgeWeight n r p S * (Ycount n r S : ℝ) := by
    apply Finset.sum_le_sum
    intro S hS
    rw [Finset.mem_filter] at hS
    obtain ⟨hS1, hS2⟩ := hS
    have hw : 0 ≤ edgeWeight n r p S := hnonneg S hS1
    have hy : (1 : ℝ) ≤ (Ycount n r S : ℝ) := by exact_mod_cast hS2
    calc edgeWeight n r p S = edgeWeight n r p S * 1 := (mul_one _).symm
      _ ≤ edgeWeight n r p S * (Ycount n r S : ℝ) := mul_le_mul_of_nonneg_left hy hw
  have h2 : ∑ S ∈ (kneserEdges n r).powerset.filter (fun S => 0 < Ycount n r S), edgeWeight n r p S * (Ycount n r S : ℝ) ≤
      ∑ S ∈ (kneserEdges n r).powerset, edgeWeight n r p S * (Ycount n r S : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro S hS _
    exact mul_nonneg (hnonneg S hS) (Nat.cast_nonneg _)
  exact h1.trans h2

end Audit.A6705
