import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7509

/-- Kneser 图的顶点集：n 元集的 r 元子集族。 -/
def kneserVerts (n r : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.powersetCard r

/-- Kneser 图的边集：顶点族中两两不交的二元子族。 -/
def kneserEdges (n r : ℕ) : Finset (Finset (Finset (Fin n))) :=
  ((kneserVerts n r).powersetCard 2).filter (fun e => ∃ s ∈ e, ∃ t ∈ e, s ≠ t ∧ Disjoint s t)

/-- 随机子图 K_p(n,r) 取到边集 S 的概率 p^|S| (1-p)^(|E|-|S|)。 -/
noncomputable def edgeWeight (n r : ℕ) (p : ℝ) (S : Finset (Finset (Finset (Fin n)))) : ℝ :=
  p ^ S.card * (1 - p) ^ ((kneserEdges n r).card - S.card)

/-- 证明步：K_p(n,r) 的边集概率总和为 1（p 是概率，故限制在 0 ≤ p ≤ 1）。
对有限边集 E 与 p∈[0,1]，Σ_{S⊆E} p^|S|(1-p)^(|E|-|S|) = 1（二项式定理）。 -/
def claim_1 : Prop :=
  ∀ (n r : ℕ) (p : ℝ), p ∈ Set.Icc 0 1 → ∑ S ∈ (kneserEdges n r).powerset, edgeWeight n r p S = 1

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
  intro n r p hp
  exact binom_norm _ _ _

end Audit.A7509
