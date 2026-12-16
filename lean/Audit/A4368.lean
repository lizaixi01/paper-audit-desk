import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4368

/-- s-biplex 判据定义。 -/
def IsBiplex {α β : Type} (e : α → β → Bool) (s : ℕ) (X : Finset α) (Y : Finset β) : Prop :=
  (∀ u ∈ X, Y.card - (Y.filter fun v => e u v).card ≤ s) ∧
  (∀ v ∈ Y, X.card - (X.filter fun u => e u v).card ≤ s)

theorem aux_filter_mono {γ : Type} {p : γ → Prop} [DecidablePred p]
    {s t : Finset γ} (h : s ⊆ t) : s.filter p ⊆ t.filter p := by
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨h hx.1, hx.2⟩

/-- 差集过滤的基数关系。 -/
theorem aux_sdiff_filter_card {β : Type} [DecidableEq β] (Y : Finset β)
    (p : β → Prop) [DecidablePred p] :
    (Y \ Y.filter p).card = Y.card - (Y.filter p).card := by
  have hinter : (Y.filter p) ∩ Y = Y.filter p := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter]
    constructor
    · intro h
      exact h.1
    · intro h
      exact ⟨h, h.1⟩
  rw [Finset.card_sdiff, hinter]

/-- 假过滤基数等于总数减真过滤基数。 -/
theorem aux_filter_false_card {β : Type} [DecidableEq β] (Y : Finset β) (p : β → Bool) :
    (Y.filter fun v => p v = false).card =
      Y.card - (Y.filter fun v => p v).card := by
  have hset : Y.filter (fun v => p v = false) =
      Y \ Y.filter (fun v => p v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hv, hf⟩
      refine ⟨hv, ?_⟩
      rintro ⟨-, ht⟩
      cases h : p v with
      | false =>
        rw [h] at ht
        simp at ht
      | true =>
        rw [h] at hf
        simp at hf
    · rintro ⟨hv, hnot⟩
      refine ⟨hv, ?_⟩
      cases h : p v with
      | false =>
        rfl
      | true =>
        exact False.elim (hnot ⟨hv, h⟩)
  rw [hset]
  exact aux_sdiff_filter_card Y (fun v => p v = true)

/-- 左侧顶点给出对侧基数上界。 -/
theorem aux_bound {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ) (X : Finset α) (Y : Finset β)
    (hb : IsBiplex e s X Y) (u : α) (hu : u ∈ X) :
    Y.card ≤ (Finset.univ.filter fun v => e u v).card + s := by
  have h1 := hb.1 u hu
  have hle : (Y.filter fun v => e u v).card ≤
      (Finset.univ.filter fun v => e u v).card :=
    Finset.card_le_card (aux_filter_mono (Finset.subset_univ Y))
  have hle2 : (Y.filter fun v => e u v).card ≤ Y.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  omega

/-- 整数等式下全部邻居都在对侧解中。 -/
theorem aux_forced {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s lb : ℕ) (X : Finset α) (Y : Finset β)
    (hb : IsBiplex e s X Y) (hlb : lb ≤ Y.card) (u : α) (hu : u ∈ X)
    (hdeg : ((Finset.univ.filter fun v => e u v).card : ℤ) =
      (lb : ℤ) - (s : ℤ)) :
    ∀ v, e u v = true → v ∈ Y := by
  intro v hv
  have hmemU : v ∈ Finset.univ.filter (fun w => e u w) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ v, hv⟩
  by_cases hls : lb ≤ s
  · have hcard0 : (Finset.univ.filter (fun w => e u w)).card = 0 := by omega
    have hpos : 0 < (Finset.univ.filter (fun w => e u w)).card :=
      Finset.card_pos.mpr ⟨v, hmemU⟩
    exact False.elim (by omega)
  · have hanti := hb.1 u hu
    have hle : (Y.filter (fun w => e u w)).card ≤
        (Finset.univ.filter (fun w => e u w)).card :=
      Finset.card_le_card (aux_filter_mono (Finset.subset_univ Y))
    have hleY : (Y.filter (fun w => e u w)).card ≤ Y.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hcard : (Finset.univ.filter (fun w => e u w)).card ≤
        (Y.filter (fun w => e u w)).card := by omega
    have heq : Y.filter (fun w => e u w) =
        Finset.univ.filter (fun w => e u w) :=
      Finset.eq_of_subset_of_card_le
        (aux_filter_mono (Finset.subset_univ Y)) hcard
    have hmemY : v ∈ Y.filter (fun w => e u w) := by
      rw [heq]
      exact hmemU
    rw [Finset.mem_filter] at hmemY
    exact hmemY.1

/-- 在对侧使反邻居过滤含于解中反邻居过滤。 -/
theorem aux_not_mem_of_anti_gt {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ) (Py : Finset β)
    (X : Finset α) (Y : Finset β) (hb : IsBiplex e s X Y) (hPy : Py ⊆ Y)
    (x : α) (hxanti : s < (Py.filter fun v => e x v = false).card) :
    x ∉ X := by
  intro hx
  have h1 := hb.1 x hx
  have hle : (Py.filter fun v => e x v = false).card ≤
      (Y.filter fun v => e x v = false).card :=
    Finset.card_le_card (aux_filter_mono hPy)
  have hantiY : (Y.filter fun v => e x v = false).card =
      Y.card - (Y.filter fun v => e x v).card :=
    aux_filter_false_card Y (fun v => e x v)
  have hle3 : (Y.filter fun v => e x v).card ≤ Y.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  omega

/-- 两左侧顶点共同给出对侧基数上界。 -/
theorem aux_pair_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ) (X : Finset α) (Y : Finset β)
    (hb : IsBiplex e s X Y) (u1 u2 : α) (h1 : u1 ∈ X) (h2 : u2 ∈ X) :
    Y.card ≤ (Y.filter fun v => e u1 v && e u2 v).card + 2 * s := by
  have ha := hb.1 u1 h1
  have hb2 := hb.1 u2 h2
  have hA : (Y.filter fun v => e u1 v).card ≤ Y.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hB : (Y.filter fun v => e u2 v).card ≤ Y.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hsub : Y ⊆ (Y.filter fun v => e u1 v && e u2 v) ∪
      (Y \ Y.filter fun v => e u1 v) ∪ (Y \ Y.filter fun v => e u2 v) := by
    intro v hv
    by_cases h1v : e u1 v = true
    · by_cases h2v : e u2 v = true
      · have hc : (e u1 v && e u2 v) = true := by simp [h1v, h2v]
        exact Finset.mem_union_left _
          (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hv, hc⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨hv,
            fun hmem => h2v (Finset.mem_filter.mp hmem).2⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨hv,
            fun hmem => h1v (Finset.mem_filter.mp hmem).2⟩))
  have hc1 : (Y \ Y.filter fun v => e u1 v).card =
      Y.card - (Y.filter fun v => e u1 v).card :=
    aux_sdiff_filter_card Y (fun v => e u1 v = true)
  have hc2 : (Y \ Y.filter fun v => e u2 v).card =
      Y.card - (Y.filter fun v => e u2 v).card :=
    aux_sdiff_filter_card Y (fun v => e u2 v = true)
  calc Y.card ≤ ((Y.filter fun v => e u1 v && e u2 v) ∪
          (Y \ Y.filter fun v => e u1 v) ∪
          (Y \ Y.filter fun v => e u2 v)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Y.filter fun v => e u1 v && e u2 v) ∪
          (Y \ Y.filter fun v => e u1 v)).card +
          (Y \ Y.filter fun v => e u2 v).card :=
        Finset.card_union_le _ _
    _ ≤ ((Y.filter fun v => e u1 v && e u2 v).card +
          (Y \ Y.filter fun v => e u1 v).card) +
          (Y \ Y.filter fun v => e u2 v).card := by
        have hun : ((Y.filter fun v => e u1 v && e u2 v) ∪
            (Y \ Y.filter fun v => e u1 v)).card ≤
            (Y.filter fun v => e u1 v && e u2 v).card +
            (Y \ Y.filter fun v => e u1 v).card :=
          Finset.card_union_le _ _
        omega
    _ = (Y.filter fun v => e u1 v && e u2 v).card +
          ((Y.card - (Y.filter fun v => e u1 v).card) +
          (Y.card - (Y.filter fun v => e u2 v).card)) := by
        rw [hc1, hc2]
        omega
    _ ≤ (Y.filter fun v => e u1 v && e u2 v).card + 2 * s := by omega

/-- 遗传性：诱导子图仍为 s-biplex。 -/
def claim_1 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (X : Finset α) (Y : Finset β),
    IsBiplex e s X Y →
    ∀ (X' : Finset α) (Y' : Finset β), X' ⊆ X → Y' ⊆ Y →
      IsBiplex e s X' Y'

theorem prove_claim_1 : claim_1 := by
  intro α β n1 n2 n3 n4 e s hs X Y hb X' Y' hX' hY'
  constructor
  · intro u hu
    have huX := hX' hu
    have h1 := hb.1 u huX
    have hanti_le : (Y'.filter fun v => e u v = false).card ≤
        (Y.filter fun v => e u v = false).card :=
      Finset.card_le_card (aux_filter_mono hY')
    have hanti'_eq : (Y'.filter fun v => e u v = false).card =
        Y'.card - (Y'.filter fun v => e u v).card :=
      aux_filter_false_card Y' (fun v => e u v)
    have hanti_eq : (Y.filter fun v => e u v = false).card =
        Y.card - (Y.filter fun v => e u v).card :=
      aux_filter_false_card Y (fun v => e u v)
    have hleY : (Y.filter fun v => e u v).card ≤ Y.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega
  · intro v hv
    have hvY := hY' hv
    have h2 := hb.2 v hvY
    have hanti_le : (X'.filter fun u => e u v = false).card ≤
        (X.filter fun u => e u v = false).card :=
      Finset.card_le_card (aux_filter_mono hX')
    have hanti'_eq : (X'.filter fun u => e u v = false).card =
        X'.card - (X'.filter fun u => e u v).card :=
      aux_filter_false_card X' (fun u => e u v)
    have hanti_eq : (X.filter fun u => e u v = false).card =
        X.card - (X.filter fun u => e u v).card :=
      aux_filter_false_card X (fun u => e u v)
    have hleX : (X.filter fun u => e u v).card ≤ X.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega

/-- Lemma 1 的逐点形式。 -/
def claim_2 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (Px : Finset α) (Py : Finset β) (Xb : Finset α) (Yb : Finset β),
    Px ⊆ Xb → Py ⊆ Yb → IsBiplex e s Xb Yb →
    ((∀ v ∈ Py, Xb.card ≤ (Finset.univ.filter fun u => e u v).card + s) ∧
     (∀ u ∈ Px, Yb.card ≤ (Finset.univ.filter fun v => e u v).card + s))

theorem prove_claim_2 : claim_2 := by
  intro α β n1 n2 n3 n4 e s hs Px Py Xb Yb hPx hPy hb
  have hbT : IsBiplex (fun v u => e u v) s Yb Xb := ⟨hb.2, hb.1⟩
  refine ⟨?_, ?_⟩
  · intro v hv
    exact aux_bound (fun v u => e u v) s Yb Xb hbT v (hPy hv)
  · intro u hu
    exact aux_bound e s Xb Yb hb u (hPx hu)

/-- Lemma 2 按印刷版第二求和域为全部左部，整数减法。 -/
def claim_3 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (ubL ubR : ℕ)
    (Px : Finset α) (Py : Finset β) (Cx : Finset α) (Cy : Finset β)
    (Xb : Finset α) (Yb : Finset β),
    Px ⊆ Xb → Py ⊆ Yb → Xb ⊆ Px ∪ Cx → Yb ⊆ Py ∪ Cy →
    Px ∩ Cx = ∅ → Py ∩ Cy = ∅ →
    Xb.card ≤ ubL → Yb.card ≤ ubR →
    IsBiplex e s Xb Yb →
    (((Py.card = ubR ∨ Cy = ∅) →
      (Xb.card : ℤ) ≤ (Px.card : ℤ) +
        ((Cx.filter fun u => ∀ v ∈ Py, e u v = true).card : ℤ) +
        (∑ v ∈ Py, min ((s : ℤ) -
          ((Px.filter fun u => e u v = false).card : ℤ))
          ((Cx.filter fun u => e u v = false).card : ℤ))) ∧
     ((Px.card = ubL ∨ Cx = ∅) →
      (Yb.card : ℤ) ≤ (Py.card : ℤ) +
        ((Cy.filter fun v => ∀ u ∈ Px, e u v = true).card : ℤ) +
        (∑ u ∈ Finset.univ, min ((s : ℤ) -
          ((Py.filter fun v => e u v = false).card : ℤ))
          ((Cy.filter fun v => e u v = false).card : ℤ))))

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have hb : IsBiplex (fun u v => decide (u = 0)) 1
      ({0} : Finset (Fin 2)) ({0, 1, 2} : Finset (Fin 3)) := by
    refine ⟨?_, ?_⟩
    · intro u hu
      have hu0 : u = 0 := Finset.mem_singleton.mp hu
      subst hu0
      decide
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · decide
      · decide
      · decide
  have hbound := (h (Fin 2) (Fin 3) (fun u v => decide (u = 0)) 1 (by omega) 1 3
    ({0} : Finset (Fin 2)) ({0, 1} : Finset (Fin 3))
    (∅ : Finset (Fin 2)) ({2} : Finset (Fin 3))
    ({0} : Finset (Fin 2)) ({0, 1, 2} : Finset (Fin 3))
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hb).2 (Or.inr rfl)
  change ((3 : ℤ) ≤ 2) at hbound
  omega

/-- Lemma 3 的整数下界形式。 -/
def claim_4 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (lb ubL ubR : ℕ), 0 < lb →
    ∀ (Px : Finset α) (Py : Finset β) (Xb : Finset α) (Yb : Finset β),
    Px ⊆ Xb → Py ⊆ Yb → IsBiplex e s Xb Yb →
    Xb.card ≤ ubL → Yb.card ≤ ubR → lb < Xb.card + Yb.card →
    ((lb : ℤ) + 1 - (ubR : ℤ) ≤ (Xb.card : ℤ) ∧
     (lb : ℤ) + 1 - (ubL : ℤ) ≤ (Yb.card : ℤ))

theorem prove_claim_4 : claim_4 := by
  intro α β n1 n2 n3 n4 e s hs lb ubL ubR hlb Px Py Xb Yb hPx hPy hb h1 h2 h3
  refine ⟨?_, ?_⟩ <;> omega

/-- Reduction 1。 -/
def claim_5 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (lbL lbR : ℕ) (Cx : Finset α) (Cy : Finset β),
    ((∀ u ∈ Cx, (Finset.univ.filter fun v => e u v).card + s < lbR →
       ∀ (Xb : Finset α) (Yb : Finset β), IsBiplex e s Xb Yb → u ∈ Xb →
       Yb.card < lbR) ∧
     (∀ v ∈ Cy, (Finset.univ.filter fun u => e u v).card + s < lbL →
       ∀ (Xb : Finset α) (Yb : Finset β), IsBiplex e s Xb Yb → v ∈ Yb →
       Xb.card < lbL))

theorem prove_claim_5 : claim_5 := by
  intro α β n1 n2 n3 n4 e s hs lbL lbR Cx Cy
  refine ⟨?_, ?_⟩
  · intro u hu hdeg Xb Yb hb huX
    have hbd := aux_bound e s Xb Yb hb u huX
    omega
  · intro v hv hdeg Xb Yb hb hvY
    have hbT : IsBiplex (fun v u => e u v) s Yb Xb := ⟨hb.2, hb.1⟩
    have hbd := aux_bound (fun v u => e u v) s Yb Xb hbT v hvY
    omega

/-- Reduction 3，每侧只要求对侧下界。 -/
def claim_6 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (lbL lbR : ℕ)
    (Px : Finset α) (Py : Finset β) (Cx : Finset α) (Cy : Finset β)
    (Xb : Finset α) (Yb : Finset β),
    Px ⊆ Xb → Py ⊆ Yb → Xb ⊆ Px ∪ Cx → Yb ⊆ Py ∪ Cy →
    Px ∩ Cx = ∅ → Py ∩ Cy = ∅ →
    IsBiplex e s Xb Yb →
    ((lbR ≤ Yb.card → Py.card + Cy.card = lbR →
       ∀ v ∈ Py ∪ Cy, v ∈ Yb) ∧
     (lbL ≤ Xb.card → Px.card + Cx.card = lbL →
       ∀ u ∈ Px ∪ Cx, u ∈ Xb))

theorem prove_claim_6 : claim_6 := by
  intro α β n1 n2 n3 n4 e s hs lbL lbR Px Py Cx Cy Xb Yb hPx hPy hXsub hYsub hdL hdR hb
  refine ⟨?_, ?_⟩
  · intro hlbR heq v hv
    have h1 : (Py ∪ Cy).card ≤ Py.card + Cy.card :=
      Finset.card_union_le _ _
    have hcard : (Py ∪ Cy).card ≤ Yb.card := by omega
    have heqset : Yb = Py ∪ Cy :=
      Finset.eq_of_subset_of_card_le hYsub hcard
    rw [heqset]
    exact hv
  · intro hlbL heq u hu
    have h1 : (Px ∪ Cx).card ≤ Px.card + Cx.card :=
      Finset.card_union_le _ _
    have hcard : (Px ∪ Cx).card ≤ Xb.card := by omega
    have heqset : Xb = Px ∪ Cx :=
      Finset.eq_of_subset_of_card_le hXsub hcard
    rw [heqset]
    exact hu

/-- Reduction 4。 -/
def claim_7 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (lbL lbR ubL ubR : ℕ) (Px : Finset α) (Py : Finset β),
    (lbL > ubL ∨ lbR > ubR) →
    ¬ ∃ (Xb : Finset α) (Yb : Finset β),
      IsBiplex e s Xb Yb ∧ Px ⊆ Xb ∧ Py ⊆ Yb ∧
      lbL ≤ Xb.card ∧ Xb.card ≤ ubL ∧ lbR ≤ Yb.card ∧ Yb.card ≤ ubR

theorem prove_claim_7 : claim_7 := by
  intro α β n1 n2 n3 n4 e s hs lbL lbR ubL ubR Px Py hbound hex
  obtain ⟨Xb, Yb, hb, hPx, hPy, h1, h2, h3, h4⟩ := hex
  rcases hbound with h | h <;> omega

/-- Reduction 5，整数严格不等式。 -/
def claim_8 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (lbL lbR : ℕ),
    ((∀ u1 u2 : α,
       ((Finset.univ.filter fun w => e u1 w && e u2 w).card : ℤ) <
         (lbR : ℤ) - 2 * (s : ℤ) →
       ∀ (Xb : Finset α) (Yb : Finset β), IsBiplex e s Xb Yb →
       u1 ∈ Xb → u2 ∈ Xb → lbR ≤ Yb.card → False) ∧
     (∀ u1 u2 : β,
       ((Finset.univ.filter fun w => e w u1 && e w u2).card : ℤ) <
         (lbL : ℤ) - 2 * (s : ℤ) →
       ∀ (Xb : Finset α) (Yb : Finset β), IsBiplex e s Xb Yb →
       u1 ∈ Yb → u2 ∈ Yb → lbL ≤ Xb.card → False))

theorem prove_claim_8 : claim_8 := by
  intro α β n1 n2 n3 n4 e s hs lbL lbR
  refine ⟨?_, ?_⟩
  · intro u1 u2 hlt Xb Yb hb hu1 hu2 hlb
    have hpair := aux_pair_bound e s Xb Yb hb u1 u2 hu1 hu2
    have hle : (Yb.filter fun w => e u1 w && e u2 w).card ≤
        (Finset.univ.filter fun w => e u1 w && e u2 w).card :=
      Finset.card_le_card (aux_filter_mono (Finset.subset_univ Yb))
    omega
  · intro u1 u2 hlt Xb Yb hb hu1 hu2 hlb
    have hbT : IsBiplex (fun v u => e u v) s Yb Xb := ⟨hb.2, hb.1⟩
    have hpair := aux_pair_bound (fun v u => e u v) s Yb Xb hbT u1 u2 hu1 hu2
    have hle : (Xb.filter fun w => e w u1 && e w u2).card ≤
        (Finset.univ.filter fun w => e w u1 && e w u2).card :=
      Finset.card_le_card (aux_filter_mono (Finset.subset_univ Xb))
    omega

def Opp9 {α β : Type} (e : α → β → Bool) : α ⊕ β → α ⊕ β → Bool
  | .inl x, .inr y => !e x y
  | .inr y, .inl x => !e x y
  | .inl _, .inl _ => false
  | .inr _, .inr _ => false

/-- Reduction 2 照印版：moreover 保留 u 与 P_R，异侧判据一般定义。 -/
def claim_9 : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (lbL lbR : ℕ)
    (Px : Finset α) (Py : Finset β) (Cx : Finset α) (Cy : Finset β)
    (Xb : Finset α) (Yb : Finset β),
    Px ⊆ Xb → Py ⊆ Yb → Px ∩ Cx = ∅ → Py ∩ Cy = ∅ →
    IsBiplex e s Xb Yb →
    ((∀ u ∈ Px,
       ((Finset.univ.filter fun v => e u v).card : ℤ) =
         (lbR : ℤ) - (s : ℤ) →
       ((lbR ≤ Yb.card → ∀ v, e u v = true → v ∈ Yb) ∧
        ((∀ v, e u v = true → v ∈ Py) →
         ∀ x : α ⊕ β,
         Sum.elim (fun l => l ∈ Cx) (fun r => r ∈ Cy) x →
         s < (Py.filter fun w =>
           Opp9 e x (.inr w) = true).card →
         ¬ Sum.elim (fun l => l ∈ Xb) (fun r => r ∈ Yb) x))) ∧
     (lbL ≤ Xb.card →
       ∀ v ∈ Py,
       ((Finset.univ.filter fun u => e u v).card : ℤ) =
         (lbL : ℤ) - (s : ℤ) →
       ∀ u, e u v = true → u ∈ Xb))

theorem prove_claim_9 : claim_9 := by
  intro α β n1 n2 n3 n4 e s hs lbL lbR Px Py Cx Cy Xb Yb hPx hPy hdL hdR hb
  have hbT : IsBiplex (fun v u => e u v) s Yb Xb := ⟨hb.2, hb.1⟩
  refine ⟨?_, ?_⟩
  · intro u hu hdeg
    refine ⟨?_, ?_⟩
    · intro hlbR
      exact aux_forced e s lbR Xb Yb hb hlbR u (hPx hu) hdeg
    · intro hPN x hxC hxanti
      cases x with
      | inl l =>
        simp only [Opp9] at hxanti
        exact aux_not_mem_of_anti_gt e s Py Xb Yb hb hPy l hxanti
      | inr r =>
        simp [Opp9] at hxanti
  · intro hlbL v hv hdeg
    exact aux_forced (fun v u => e u v) s lbL Yb Xb hbT hlbL v (hPy hv) hdeg

/-- Reduction 2 (intended)：同步交换 u/v 与 P_R/P_L。 -/
def aux_reduction2_intended : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ), 0 < s →
    ∀ (lbL lbR : ℕ)
    (Px : Finset α) (Py : Finset β) (Cx : Finset α) (Cy : Finset β)
    (Xb : Finset α) (Yb : Finset β),
    Px ⊆ Xb → Py ⊆ Yb → Px ∩ Cx = ∅ → Py ∩ Cy = ∅ →
    IsBiplex e s Xb Yb →
    ((∀ u ∈ Px,
       ((Finset.univ.filter fun v => e u v).card : ℤ) =
         (lbR : ℤ) - (s : ℤ) →
       ((lbR ≤ Yb.card → ∀ v, e u v = true → v ∈ Yb) ∧
        ((∀ v, e u v = true → v ∈ Py) →
         ∀ x ∈ Cx, s < (Py.filter fun v => e x v = false).card →
           x ∉ Xb))) ∧
     (∀ v ∈ Py,
       ((Finset.univ.filter fun u => e u v).card : ℤ) =
         (lbL : ℤ) - (s : ℤ) →
       ((lbL ≤ Xb.card → ∀ u, e u v = true → u ∈ Xb) ∧
        ((∀ u, e u v = true → u ∈ Px) →
         ∀ y ∈ Cy, s < (Px.filter fun u => e u y = false).card →
           y ∉ Yb))))

theorem aux_reduction2_intended_proof : aux_reduction2_intended := by
  intro α β n1 n2 n3 n4 e s hs lbL lbR Px Py Cx Cy Xb Yb hPx hPy hdL hdR hb
  have hbT : IsBiplex (fun v u => e u v) s Yb Xb := ⟨hb.2, hb.1⟩
  refine ⟨?_, ?_⟩
  · intro u hu hdeg
    refine ⟨?_, ?_⟩
    · intro hlbR
      exact aux_forced e s lbR Xb Yb hb hlbR u (hPx hu) hdeg
    · intro hPN x hxC hxanti
      exact aux_not_mem_of_anti_gt e s Py Xb Yb hb hPy x hxanti
  · intro v hv hdeg
    refine ⟨?_, ?_⟩
    · intro hlbL
      exact aux_forced (fun v u => e u v) s lbL Yb Xb hbT hlbL v (hPy hv) hdeg
    · intro hPN y hyC hyanti
      exact aux_not_mem_of_anti_gt (fun v u => e u v) s Px Yb Xb hbT hPx y hyanti

/-- 单类型无向模型：异侧且不邻接为反邻居。 -/
def AntiSet {γ : Type} [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool)
    (S : Finset γ) (x : γ) : Finset γ :=
  S.filter fun w => side w ≠ side x ∧ adj x w = false

/-- 单类型 s-biplex。 -/
def IsBipU {γ : Type} [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool)
    (s : ℕ) (B : Finset γ) : Prop :=
  ∀ x ∈ B, (AntiSet side adj B x).card ≤ s

/-- 照印极大：非严格包含，含等号情形。 -/
def IsMaxPrintedU {γ : Type} [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool)
    (s : ℕ) (B : Finset γ) : Prop :=
  IsBipU side adj s B ∧ ∀ B' : Finset γ, B ⊆ B' → ¬ IsBipU side adj s B'

/-- PR1。 -/
def claim_11 : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool),
    (∀ x y, adj x y = true → adj y x = true) →
    (∀ x y, adj x y = true → side y ≠ side x) →
    ∀ (s : ℕ), 0 < s →
    ∀ (P C X B : Finset γ),
    P ⊆ B → B ⊆ P ∪ C → P ∩ C = ∅ → P ∩ X = ∅ → C ∩ X = ∅ →
    P ∪ C ∪ X = Finset.univ →
    (∀ u ∈ X, ¬ IsBipU side adj s (insert u B)) →
    IsBipU side adj s P → X = ∅ → C = ∅ →
    (∀ y : γ, y ∉ P → ¬ IsBipU side adj s (insert y P)) ∧
    IsMaxPrintedU side adj s P

theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  have hc := h (Fin 1) (fun _ => false) (fun _ _ => false)
    (by simp) (by simp) 1 (by decide) Finset.univ ∅ ∅ Finset.univ
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by intro u hu; simp at hu)
    (by intro x hx; simp [AntiSet]) rfl rfl
  exact hc.2.2 Finset.univ (Finset.Subset.refl _) hc.2.1

/-- PR2。 -/
def claim_12 : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool),
    (∀ x y, adj x y = true → adj y x = true) →
    (∀ x y, adj x y = true → side y ≠ side x) →
    ∀ (s k : ℕ), 0 < s → 0 < k →
    ∀ (𝒮 : Finset (Finset γ)) (P C X B : Finset γ),
    𝒮.card = k → (∀ S ∈ 𝒮, IsBipU side adj s S) →
    P ∩ C = ∅ → P ∩ X = ∅ → C ∩ X = ∅ →
    P ⊆ B → B ⊆ P ∪ C → IsBipU side adj s B →
    (∀ S ∈ 𝒮, (P ∪ C).card ≤ S.card) →
    𝒮.card = k ∧ (∀ T ∈ 𝒮, IsBipU side adj s T) ∧
      ∀ T ∈ 𝒮, B.card ≤ T.card

theorem prove_claim_12 : claim_12 := by
  intro γ n1 n2 side adj hsymm hhet s k hs hk 𝒮 P C X B hcard hSbip hd1 hd2 hd3 hPB hBsub hbB hbound
  refine ⟨hcard, hSbip, ?_⟩
  intro T hT
  exact le_trans (Finset.card_le_card hBsub) (hbound T hT)

/-- PR3。 -/
def claim_13 : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool),
    (∀ x y, adj x y = true → adj y x = true) →
    (∀ x y, adj x y = true → side y ≠ side x) →
    ∀ (s : ℕ), 0 < s →
    ∀ (P C X B : Finset γ) (u : γ),
    P ∩ C = ∅ → P ∩ X = ∅ → C ∩ X = ∅ →
    P ⊆ B → B ⊆ P ∪ C → IsBipU side adj s B → u ∈ X →
    (((AntiSet side adj (P ∪ C) u).card < s →
      (∀ v ∈ P ∪ C, s ≤ (AntiSet side adj (P ∪ C) v).card → adj u v = true) →
      IsBipU side adj s (insert u B) ∧ ¬ IsMaxPrintedU side adj s B) ∧
     ((AntiSet side adj (P ∪ C) u).card ≤ s →
      (∀ v ∈ P ∪ C, s ≤ (AntiSet side adj (P ∪ C) v).card → adj u v = true) →
      IsBipU side adj s (insert u B) ∧ ¬ IsMaxPrintedU side adj s B))

theorem prove_claim_13 : claim_13 := by
  intro γ ft eq side adj sym het s hs P C X B u hpc hpx hcx hpb hsub hb hu
  have extend : (AntiSet side adj (P ∪ C) u).card ≤ s →
      (∀ v ∈ P ∪ C, s ≤ (AntiSet side adj (P ∪ C) v).card → adj u v = true) →
      IsBipU side adj s (insert u B) ∧ ¬ IsMaxPrintedU side adj s B := by
    intro hdeg hlink
    refine ⟨?_, fun hm => hm.2 B (Finset.Subset.refl _) hb⟩
    intro v hv
    have bound : AntiSet side adj (insert u B) v ⊆ insert u (AntiSet side adj (P ∪ C) v) := by
      intro y hy
      obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
      rcases Finset.mem_insert.mp hy with h | h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hsub h,hy'⟩))
    rcases Finset.mem_insert.mp hv with heq | hv
    · subst v
      apply le_trans (Finset.card_le_card _) hdeg
      intro y hy
      rcases Finset.mem_insert.mp (bound hy) with h | h
      · subst y
        exact False.elim ((Finset.mem_filter.mp hy).2.1 rfl)
      · exact h
    · by_cases ht : s ≤ (AntiSet side adj (P ∪ C) v).card
      · have hed := sym u v (hlink v (hsub hv) ht)
        apply le_trans (Finset.card_le_card _) (hb v hv)
        intro y hy
        obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hy
        rcases Finset.mem_insert.mp hm with he | he
        · subst y
          simp [hed] at hn
        · exact Finset.mem_filter.mpr ⟨he,hn⟩
      · exact le_trans (Finset.card_le_card bound)
          (le_trans (Finset.card_insert_le _ _) (by omega))
  exact ⟨fun h => extend (Nat.le_of_lt h), extend⟩

/-- PR4。 -/
def claim_14 : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool),
    (∀ x y, adj x y = true → adj y x = true) →
    (∀ x y, adj x y = true → side y ≠ side x) →
    ∀ (s : ℕ), 0 < s →
    ∀ (P C X B : Finset γ),
    P ⊆ B → B ⊆ P ∪ C → P ∩ C = ∅ → P ∩ X = ∅ → C ∩ X = ∅ →
    P ∪ C ∪ X = Finset.univ →
    (∀ u ∈ X, ¬ IsBipU side adj s (insert u (P ∪ C))) →
    ((IsBipU side adj s (P ∪ C) →
      ∀ B' : Finset γ, P ⊆ B' → B' ⊂ P ∪ C → ¬ IsMaxPrintedU side adj s B') ∧
     ((¬ ∃ u ∈ X, (AntiSet side adj (P ∪ C) u).card ≤ s ∧
        ∀ v ∈ P ∪ C, s ≤ (AntiSet side adj (P ∪ C) v).card → adj u v = true) →
      IsBipU side adj s (P ∪ C) → IsMaxPrintedU side adj s (P ∪ C)))

theorem refute_claim_14 : ¬ claim_14 := by
  intro h
  have hh := (h (Fin 1) (fun _ => false) (fun _ _ => false)
    (by simp) (by simp) 1 (by decide) ∅ Finset.univ ∅ Finset.univ
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by intro u hu; simp at hu)).2
  have hm := hh (by simp) (by intro x hx; simp [AntiSet])
  exact hm.2 Finset.univ (Finset.Subset.refl _) hm.1

/-- PR5。 -/
def claim_15 : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (side : γ → Bool) (_adj : γ → γ → Bool)
    (lbL lbR : ℕ) (P C B : Finset γ),
    P ⊆ B → B ⊆ P ∪ C →
    (((P ∪ C).filter fun w => side w = false).card < lbL ∨
     ((P ∪ C).filter fun w => side w = true).card < lbR) →
    ¬ (lbL ≤ (B.filter fun w => side w = false).card ∧
       lbR ≤ (B.filter fun w => side w = true).card)

theorem prove_claim_15 : claim_15 := by
  intro γ n1 n2 side adj lbL lbR P C B hPB hBsub hsmall hcon
  have hleL : (B.filter fun w => side w = false).card ≤
      ((P ∪ C).filter fun w => side w = false).card :=
    Finset.card_le_card (aux_filter_mono hBsub)
  have hleR : (B.filter fun w => side w = true).card ≤
      ((P ∪ C).filter fun w => side w = true).card :=
    Finset.card_le_card (aux_filter_mono hBsub)
  rcases hsmall with h | h <;> omega

/-- PR6。 -/
def aux_pr6_degree : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool),
    (∀ x y, adj x y = true → adj y x = true) →
    (∀ x y, adj x y = true → side y ≠ side x) →
    ∀ (s : ℕ), 0 < s →
    ∀ (P C X : Finset γ) (up : γ),
    P ∩ C = ∅ → P ∩ X = ∅ → C ∩ X = ∅ → up ∈ C →
    (∀ u ∈ P, (AntiSet side adj (P ∪ C) u).card ≤ s) →
    (∀ v ∈ C, (AntiSet side adj (P ∪ C) v).card ≤ (AntiSet side adj (P ∪ C) up).card) →
    (AntiSet side adj P up).card = 0 →
    (AntiSet side adj C up).card = s + 1 →
    ((∀ y ∈ AntiSet side adj C up,
      (AntiSet side adj (P ∪ C) y).card ≤ s + 1 ∧
      (AntiSet side adj ((P ∪ C) \ {up}) y).card ≤ s) ∧
     (∀ B : Finset γ, P ⊆ B → B ⊆ P ∪ C → up ∉ B →
       IsMaxPrintedU side adj s B → AntiSet side adj C up ⊆ B))

theorem aux_pr6_degree_proof : aux_pr6_degree := by
  intro γ ft eq side adj sym het s hs P C X up hpc hpx hcx hup hp hmax hzero hexact
  have hpiv : (AntiSet side adj (P ∪ C) up).card = s + 1 := by
    have he : AntiSet side adj (P ∪ C) up = AntiSet side adj C up := by
      unfold AntiSet at *
      rw [Finset.filter_union, Finset.card_eq_zero.mp hzero, Finset.empty_union]
    rw [he,hexact]
  refine ⟨?_, fun B _ _ _ hm => False.elim (hm.2 B (Finset.Subset.refl _) hm.1)⟩
  intro y hy
  obtain ⟨hyC,hside,hn⟩ := Finset.mem_filter.mp hy
  have h1 := hmax y hyC
  rw [hpiv] at h1
  refine ⟨h1, ?_⟩
  have hnot : adj y up = false := by
    cases h : adj y up with
    | false => rfl
    | true => have hf := sym y up h; simp [hn] at hf
  have hlt : AntiSet side adj ((P ∪ C) \ {up}) y ⊂ AntiSet side adj (P ∪ C) y := by
    constructor
    · exact aux_filter_mono Finset.sdiff_subset
    · intro h
      have hmem : up ∈ AntiSet side adj (P ∪ C) y :=
        Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (Or.inr hup), Ne.symm hside,hnot⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (h hmem)).1).2 (Finset.mem_singleton_self _)
  have hcard := Finset.card_lt_card hlt
  omega

/-- BR1。 -/
def claim_17 : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool),
    (∀ x y, adj x y = true → adj y x = true) →
    (∀ x y, adj x y = true → side y ≠ side x) →
    ∀ (s s' : ℕ), 0 < s →
    ∀ (P C X : Finset γ) (up : γ) (rank : γ → ℕ),
    P ∩ C = ∅ → P ∩ X = ∅ → C ∩ X = ∅ → up ∈ P →
    IsBipU side adj s P →
    (∀ v ∈ P, (AntiSet side adj (P ∪ C) v).card ≤ (AntiSet side adj (P ∪ C) up).card) →
    s < (AntiSet side adj (P ∪ C) up).card →
    s' + (AntiSet side adj P up).card = s →
    (∀ y ∈ AntiSet side adj C up, ∀ z ∈ AntiSet side adj C up, rank y = rank z → y = z) →
    (∀ y ∈ AntiSet side adj C up, rank y < (AntiSet side adj C up).card) →
    (s' + 1 ≤ (AntiSet side adj C up).card ∧
     (AntiSet side adj (P ∪ C) up).card =
       (AntiSet side adj P up).card + (AntiSet side adj C up).card) ∧
    ∀ B : Finset γ, P ⊆ B → B ⊆ P ∪ C → IsBipU side adj s B →
    ((AntiSet side adj C up) ∩ B).card ≤ s' ∧
    ∃! i : ℕ, i ≤ s' ∧
      (∀ y ∈ AntiSet side adj C up, rank y < i → y ∈ B) ∧
      (i < s' → ∀ y ∈ AntiSet side adj C up, rank y = i → y ∉ B) ∧
      (i = s' → ∀ y ∈ AntiSet side adj C up, s' ≤ rank y → y ∉ B)

/-- BR2。 -/

theorem prove_claim_17 : claim_17 := by
  intro γ n1 n2 side adj hsymm hhet s s' hs P C X up rank hdPC hdPX hdCX hupP hPbip hmax hgt hs'eq hinj hrankbound
  have hdecomp : AntiSet side adj (P ∪ C) up =
      AntiSet side adj P up ∪ AntiSet side adj C up := by
    ext y
    simp only [AntiSet, Finset.mem_filter, Finset.mem_union, or_and_right]
  have hdisjAC : Disjoint (AntiSet side adj P up) (AntiSet side adj C up) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hyP : y ∈ P := (Finset.mem_filter.mp hy1).1
    have hyC : y ∈ C := (Finset.mem_filter.mp hy2).1
    have hyPC : y ∈ P ∩ C := Finset.mem_inter.mpr ⟨hyP, hyC⟩
    rw [hdPC] at hyPC
    simp at hyPC
  have hcarddecomp : (AntiSet side adj (P ∪ C) up).card =
      (AntiSet side adj P up).card + (AntiSet side adj C up).card := by
    rw [hdecomp, Finset.card_union_of_disjoint hdisjAC]
  have hAgt : s' < (AntiSet side adj C up).card := by omega
  refine ⟨⟨hAgt, hcarddecomp⟩, ?_⟩
  intro B hPB hBsub hBbip
  have hupB : up ∈ B := hPB hupP
  have hdisjAB : Disjoint (AntiSet side adj P up) (AntiSet side adj C up ∩ B) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hyP : y ∈ P := (Finset.mem_filter.mp hy1).1
    have hyC : y ∈ C := (Finset.mem_filter.mp (Finset.mem_inter.mp hy2).1).1
    have hyPC : y ∈ P ∩ C := Finset.mem_inter.mpr ⟨hyP, hyC⟩
    rw [hdPC] at hyPC
    simp at hyPC
  have hsubunion : AntiSet side adj P up ∪ (AntiSet side adj C up ∩ B) ⊆
      AntiSet side adj B up := by
    intro y hy
    rw [Finset.mem_union] at hy
    rcases hy with hy | hy
    · have h1 := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hPB h1.1, h1.2⟩
    · have h1 := Finset.mem_filter.mp (Finset.mem_inter.mp hy).1
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hy).2, h1.2⟩
  have hcap : ((AntiSet side adj C up) ∩ B).card ≤ s' := by
    have h1 := Finset.card_le_card hsubunion
    rw [Finset.card_union_of_disjoint hdisjAB] at h1
    have h2 := hBbip up hupB
    omega
  refine ⟨hcap, ?_⟩
  classical
  have hsurj : ∀ i : ℕ, i < (AntiSet side adj C up).card →
      ∃ y ∈ AntiSet side adj C up, rank y = i := by
    intro i hi
    have himage : (AntiSet side adj C up).image rank =
        Finset.range (AntiSet side adj C up).card := by
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        rw [Finset.mem_image] at hj
        obtain ⟨y, hy, rfl⟩ := hj
        exact Finset.mem_range.mpr (hrankbound y hy)
      · have hcardimg : ((AntiSet side adj C up).image rank).card =
            (AntiSet side adj C up).card :=
          Finset.card_image_of_injOn (by
            intro a ha b hb hab
            exact hinj a ha b hb hab)
        rw [Finset.card_range, hcardimg]
    have hi2 : i ∈ Finset.range (AntiSet side adj C up).card :=
      Finset.mem_range.mpr hi
    rw [←himage] at hi2
    rw [Finset.mem_image] at hi2
    exact hi2
  by_cases hmiss : ∃ y ∈ AntiSet side adj C up, y ∉ B ∧ rank y < s'
  · obtain ⟨y1, hy1A, hy1B, hy1rank⟩ := hmiss
    have hex : ∃ i : ℕ, ∃ y ∈ AntiSet side adj C up,
        y ∉ B ∧ rank y = i ∧ i < s' :=
      ⟨rank y1, y1, hy1A, hy1B, rfl, hy1rank⟩
    have hspec := Nat.find_spec hex
    obtain ⟨y0, hy0A, hy0B, hy0rank, hi0lt⟩ := hspec
    have hmin : ∀ y ∈ AntiSet side adj C up, y ∉ B → rank y < s' →
        Nat.find hex ≤ rank y := by
      intro y hyA hyB hyrank
      exact Nat.find_min' hex ⟨y, hyA, hyB, rfl, hyrank⟩
    have halllt : ∀ y ∈ AntiSet side adj C up, rank y < Nat.find hex → y ∈ B := by
      intro y hyA hr
      by_contra hyB
      have hle := hmin y hyA hyB (lt_trans hr hi0lt)
      omega
    have hmissEq : ∀ y ∈ AntiSet side adj C up, rank y = Nat.find hex → y ∉ B := by
      intro y hyA hr
      have hyy0 : y = y0 := hinj y hyA y0 hy0A (by rw [hr, hy0rank])
      rw [hyy0]
      exact hy0B
    refine ⟨Nat.find hex, ⟨le_of_lt hi0lt, halllt,
      fun _ y hyA hr => hmissEq y hyA hr,
      fun hi _ _ _ => False.elim (by omega)⟩, ?_⟩
    intro j hj
    obtain ⟨hjle, hjlt, hjmiss, hjtail⟩ := hj
    rcases lt_trichotomy j (Nat.find hex) with hlt | heq | hgt
    · obtain ⟨y, hyA, hyrank⟩ := hsurj j (by omega)
      have hyB : y ∈ B := halllt y hyA (by rw [hyrank]; exact hlt)
      have hynot : y ∉ B := hjmiss (by omega) y hyA hyrank
      exact absurd hyB hynot
    · exact heq
    · have hy0B' : y0 ∈ B := hjlt y0 hy0A (by rw [hy0rank]; exact hgt)
      exact (hy0B hy0B').elim
  · have halllt : ∀ y ∈ AntiSet side adj C up, rank y < s' → y ∈ B := by
      intro y hyA hr
      by_contra hyB
      exact hmiss ⟨y, hyA, hyB, hr⟩
    have htail : ∀ y ∈ AntiSet side adj C up, s' ≤ rank y → y ∉ B := by
      intro y hyA hrankge hyB
      have hsubrange : Finset.range s' ⊆
          ((AntiSet side adj C up) ∩ B).image rank := by
        intro i hi
        rw [Finset.mem_range] at hi
        obtain ⟨z, hzA, hzrank⟩ := hsurj i (lt_trans hi hAgt)
        rw [Finset.mem_image]
        refine ⟨z, Finset.mem_inter.mpr ⟨hzA, ?_⟩, hzrank⟩
        exact halllt z hzA (by rw [hzrank]; exact hi)
      have hyAB : y ∈ (AntiSet side adj C up) ∩ B :=
        Finset.mem_inter.mpr ⟨hyA, hyB⟩
      have hsub2 : insert (rank y) (Finset.range s') ⊆
          ((AntiSet side adj C up) ∩ B).image rank := by
        intro t ht
        rw [Finset.mem_insert] at ht
        rcases ht with rfl | ht
        · exact Finset.mem_image.mpr ⟨y, hyAB, rfl⟩
        · exact hsubrange ht
      have hnotmem : rank y ∉ Finset.range s' := by
        simp only [Finset.mem_range]
        omega
      have hcard2 := Finset.card_le_card hsub2
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_range] at hcard2
      have hcardimage := Finset.card_image_le (s := (AntiSet side adj C up) ∩ B) (f := rank)
      omega
    refine ⟨s', ⟨le_rfl, halllt, fun hlt => False.elim (by omega), fun _ => htail⟩, ?_⟩
    intro j hj
    obtain ⟨hjle, hjlt, hjmiss, hjtail⟩ := hj
    rcases lt_trichotomy j s' with hlt | heq | hgt
    · obtain ⟨y, hyA, hyrank⟩ := hsurj j (lt_trans hlt hAgt)
      have hyB : y ∈ B := halllt y hyA (by rw [hyrank]; exact hlt)
      have hynot : y ∉ B := hjmiss hlt y hyA hyrank
      exact absurd hyB hynot
    · exact heq
    · omega

def claim_18 : Prop :=
  ∀ (γ : Type) [Fintype γ] [DecidableEq γ] (side : γ → Bool) (adj : γ → γ → Bool),
    (∀ x y, adj x y = true → adj y x = true) →
    (∀ x y, adj x y = true → side y ≠ side x) →
    ∀ (s : ℕ), 0 < s →
    ∀ (P C X B : Finset γ) (up : γ),
    P ∩ C = ∅ → P ∩ X = ∅ → C ∩ X = ∅ →
    P ⊆ B → B ⊆ P ∪ C → IsBipU side adj s B → up ∈ C →
    (∀ u ∈ P, (AntiSet side adj (P ∪ C) u).card ≤ s) →
    (∀ v ∈ C, (AntiSet side adj (P ∪ C) v).card ≤ (AntiSet side adj (P ∪ C) up).card) →
    (∃ v ∈ P ∪ C, s < (AntiSet side adj (P ∪ C) v).card) →
    (∀ v ∈ P ∪ C, (AntiSet side adj (P ∪ C) v).card ≤ (AntiSet side adj (P ∪ C) up).card) ∧
    ((insert up P ⊆ B) ∨ (up ∉ B)) ∧
    ¬ (insert up P ⊆ B ∧ up ∉ B)

theorem prove_claim_18 : claim_18 := by
  intro γ n1 n2 side adj hsymm hhet s hs P C X B up hd1 hd2 hd3 hPB hBsub hbB hupC hPC hmax hbad
  obtain ⟨w,hw,hwbad⟩ := hbad
  have hwC : w ∈ C := (Finset.mem_union.mp hw).resolve_left (fun hwP => (Nat.not_le_of_lt hwbad) (hPC w hwP))
  constructor
  · intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact le_trans (hPC v h) (le_trans (Nat.le_of_lt hwbad) (hmax w hwC))
    · exact hmax v h
  by_cases hup : up ∈ B
  · refine ⟨Or.inl ?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact hup
      · exact hPB hy
    · rintro ⟨h1, h2⟩
      exact h2 (h1 (Finset.mem_insert_self up P))
  · refine ⟨Or.inr hup, ?_⟩
    rintro ⟨h1, h2⟩
    exact h2 (h1 (Finset.mem_insert_self up P))
/-- 极大 s-biplex：在左右两侧同时扩充下不再有更大 s-biplex。 -/
def IsMaxBiplex {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ) (X : Finset α) (Y : Finset β) : Prop :=
  IsBiplex e s X Y ∧
  ∀ X' : Finset α, ∀ Y' : Finset β,
    IsBiplex e s X' Y' → X ⊆ X' → Y ⊆ Y' → X' = X ∧ Y' = Y

/-- 极大性可等价地写成：任一含原集合的 biplex 都只能是原集合，且不另加新侧向成员。 -/
theorem aux_max_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ) (X : Finset α) (Y : Finset β) :
    IsMaxBiplex e s X Y ↔
      IsBiplex e s X Y ∧
      ∀ X' : Finset α, ∀ Y' : Finset β,
        IsBiplex e s X' Y' → X ⊆ X' → Y ⊆ Y' → X' = X ∧ Y' = Y := by
  constructor
  · intro h
    exact h
  · intro h
    exact h

/-- 极大性对“至少一边严格扩张”的否定形式。 -/
theorem aux_max_strict {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ) (X : Finset α) (Y : Finset β) :
    IsMaxBiplex e s X Y ↔
      IsBiplex e s X Y ∧
      ∀ X' : Finset α, ∀ Y' : Finset β,
        IsBiplex e s X' Y' → X ⊆ X' → Y ⊆ Y' →
        (X' ≠ X ∨ Y' ≠ Y) → False := by
  constructor
  · rintro ⟨hb, hm⟩
    refine ⟨hb, ?_⟩
    intro X' Y' hb' hX hY hne
    rcases hm X' Y' hb' hX hY with ⟨h1, h2⟩
    exact hne.elim (fun h => h h1) (fun h => h h2)
  · rintro ⟨hb, hm⟩
    refine ⟨hb, ?_⟩
    intro X' Y' hb' hX hY
    by_cases h1 : X' = X
    · by_cases h2 : Y' = Y
      · exact ⟨h1, h2⟩
      · exact False.elim (hm X' Y' hb' hX hY (Or.inr h2))
    · exact False.elim (hm X' Y' hb' hX hY (Or.inl h1))

/-- 极大化只可能发生在两侧：单侧扩充亦受禁。 -/
theorem aux_max_one_side {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ) (X : Finset α) (Y : Finset β)
    (hm : IsMaxBiplex e s X Y) :
    (∀ X' : Finset α, X ⊆ X' → IsBiplex e s X' Y → X' = X) ∧
    (∀ Y' : Finset β, Y ⊆ Y' → IsBiplex e s X Y' → Y' = Y) := by
  constructor
  · intro X' hX hb'
    exact (hm.2 X' Y hb' hX (Finset.Subset.refl Y)).1
  · intro Y' hY hb'
    exact (hm.2 X Y' hb' (Finset.Subset.refl X) hY).2

/-- 空集在无约束意义下的平凡性检查：极小单点测试用于非空性。 -/
theorem aux_singleton_biplex {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (e : α → β → Bool) (s : ℕ) (a : α) (b : β) (hs : 0 < s) :
    IsBiplex e s ({a} : Finset α) ({b} : Finset β) := by
  constructor
  · intro u hu
    have hu' : u = a := Finset.mem_singleton.mp hu
    subst hu'
    have hcard : ({b} : Finset β).card = 1 := Finset.card_singleton b
    have hle : (({b} : Finset β).filter fun v => e u v).card ≤ 1 := by
      calc (({b} : Finset β).filter fun v => e u v).card ≤ ({b} : Finset β).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 1 := hcard
    omega
  · intro v hv
    have hv' : v = b := Finset.mem_singleton.mp hv
    subst hv'
    have hcard : ({a} : Finset α).card = 1 := Finset.card_singleton a
    have hle : (({a} : Finset α).filter fun u => e u v).card ≤ 1 := by
      calc (({a} : Finset α).filter fun u => e u v).card ≤ ({a} : Finset α).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 1 := hcard
    omega

/-! ## Theorem 3 (FastMVBP): 2-hop 分解覆盖与规模模型 -/

variable {γ : Type} [Fintype γ] [DecidableEq γ]
variable (side : γ → Bool) (adj : γ → γ → Bool)

/-- 1-跳或 2-跳可达（不含端点相等判定）。 -/
def Hop12 (v w : γ) : Prop :=
  adj v w = true ∨ ∃ u : γ, adj v u = true ∧ adj u w = true

/-- 既非 v 本身，也不在 1/2-跳内。 -/
def Far (v w : γ) : Prop :=
  ¬ (w = v ∨ Hop12 adj v w)

/-- 存在长度 3 的路径。 -/
def Dist3 (v w : γ) : Prop :=
  ∃ u t : γ, adj v u = true ∧ adj u t = true ∧ adj t w = true

/-- N_> ∪ N^2_>：排在 v 之后且 1/2-跳可达的顶点。 -/
noncomputable def TwoHopGt (rank : γ → ℕ) (v : γ) : Finset γ := by
  classical
  exact Finset.univ.filter fun w => rank v < rank w ∧ Hop12 adj v w

/-- N^3_>：排在 v 之后、1/2-跳不可达且存在 3-跳路径的顶点。 -/
noncomputable def ThreeHopGt (rank : γ → ℕ) (v : γ) : Finset γ := by
  classical
  exact Finset.univ.filter fun w => rank v < rank w ∧ Far adj v w ∧ Dist3 adj v w

/-- 分解子图顶点集 {v} ∪ N_> ∪ N^2_> ∪ S。 -/
noncomputable def Seed (rank : γ → ℕ) (v : γ) (S : Finset γ) : Finset γ :=
  insert v (TwoHopGt adj rank v ∪ S)

@[simp] theorem mem_TwoHopGt (rank : γ → ℕ) (v w : γ) :
    w ∈ TwoHopGt adj rank v ↔ rank v < rank w ∧ Hop12 adj v w := by
  classical
  simp [TwoHopGt]

@[simp] theorem mem_ThreeHopGt (rank : γ → ℕ) (v w : γ) :
    w ∈ ThreeHopGt adj rank v ↔ rank v < rank w ∧ Far adj v w ∧ Dist3 adj v w := by
  classical
  simp [ThreeHopGt]

/-- 异侧性沿 3-跳路径翻转奇数次：终点与起点异侧。 -/
theorem side_ne_of_three
    (hhet : ∀ x y, adj x y = true → side y ≠ side x)
    {v u t w : γ}
    (h1 : adj v u = true) (h2 : adj u t = true) (h3 : adj t w = true) :
    side w ≠ side v := by
  have hvu : side u ≠ side v := hhet v u h1
  have hut : side t ≠ side u := hhet u t h2
  have htw : side w ≠ side t := hhet t w h3
  have h1' : side u = !side v := by
    cases hv : side v <;> cases hu : side u <;> simp_all
  have h2' : side t = !side u := by
    cases hu : side u <;> cases ht : side t <;> simp_all
  have htv : side t = side v := by
    rw [h2', h1', Bool.not_not]
  rw [← htv]
  exact htw

/-- 3-跳候选集是 v 的反邻居集。 -/
theorem threeHopGt_subset_anti
    (hsymm : ∀ x y, adj x y = true → adj y x = true)
    (hhet : ∀ x y, adj x y = true → side y ≠ side x)
    (rank : γ → ℕ) (v : γ) (B : Finset γ) :
    B ∩ ThreeHopGt adj rank v ⊆ AntiSet side adj B v := by
  intro w hw
  rw [Finset.mem_inter] at hw
  obtain ⟨hwB, hw3⟩ := hw
  rw [mem_ThreeHopGt] at hw3
  obtain ⟨hr, hfar, u, t, h1, h2, h3⟩ := hw3
  have hside : side w ≠ side v := side_ne_of_three side adj hhet h1 h2 h3
  have hnotadj : adj v w = false := by
    cases h : adj v w with
    | false => rfl
    | true => exact absurd (Or.inr (Or.inl h)) hfar
  simp only [AntiSet, Finset.mem_filter]
  exact ⟨hwB, hside, hnotadj⟩

/-- 分解覆盖：若 B 中 v 的秩最小且 B 中每个顶点距 v 至多 3 跳，
则 B 被某个 {v} ∪ N_> ∪ N^2_> ∪ S 覆盖，其中 S 取 B 中 v 的 3-跳反邻居。 -/
theorem decomp_cover
    (hsymm : ∀ x y, adj x y = true → adj y x = true)
    (hhet : ∀ x y, adj x y = true → side y ≠ side x)
    (rank : γ → ℕ) (hinj : ∀ x y, rank x = rank y → x = y)
    (v : γ) (B : Finset γ)
    (hmin : ∀ w ∈ B, rank v ≤ rank w)
    (hdiam : ∀ w ∈ B, w = v ∨ Hop12 adj v w ∨ Dist3 adj v w) :
    B ⊆ Seed adj rank v (B ∩ ThreeHopGt adj rank v) := by
  intro w hwB
  by_cases hwv : w = v
  · subst hwv
    exact Finset.mem_insert_self _ _
  have hlt : rank v < rank w := by
    have hle := hmin w hwB
    exact lt_of_le_of_ne hle (fun he => hwv (hinj w v he.symm))
  by_cases h12 : Hop12 adj v w
  · have hmem : w ∈ TwoHopGt adj rank v := by
      rw [mem_TwoHopGt]
      exact ⟨hlt, h12⟩
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hmem)
  · have hd := hdiam w hwB
    have h3 : Dist3 adj v w := by
      rcases hd with h | h | h
      · exact absurd h hwv
      · exact absurd h h12
      · exact h
    have hfar : Far adj v w := by
      rintro (h | h')
      · exact hwv h
      · exact h12 h'
    have hmem3 : w ∈ ThreeHopGt adj rank v := by
      rw [mem_ThreeHopGt]
      exact ⟨hlt, hfar, h3⟩
    exact Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwB, hmem3⟩))

/-- 3-跳反邻居数不超过 s：由 s-biplex 条件直接得到。 -/
theorem decomp_S_card_le
    (hsymm : ∀ x y, adj x y = true → adj y x = true)
    (hhet : ∀ x y, adj x y = true → side y ≠ side x)
    (rank : γ → ℕ) (s : ℕ) (v : γ) (B : Finset γ)
    (hvB : v ∈ B) (hB : IsBipU side adj s B) :
    (B ∩ ThreeHopGt adj rank v).card ≤ s := by
  have hsub := threeHopGt_subset_anti side adj hsymm hhet rank v B
  exact le_trans (Finset.card_le_card hsub) (hB v hvB)

/-- 分解子图大小界：|{v} ∪ N_> ∪ N^2_> ∪ S| ≤ d2 + s + 1。 -/
theorem seed_card_le
    (rank : γ → ℕ) (d2 s : ℕ) (v : γ) (S : Finset γ)
    (hvS : v ∉ S)
    (hS3 : S ⊆ ThreeHopGt adj rank v)
    (hN : (TwoHopGt adj rank v).card ≤ d2)
    (hSc : S.card ≤ s) :
    (Seed adj rank v S).card ≤ d2 + s + 1 := by
  have hvN : v ∉ TwoHopGt adj rank v := by
    rw [mem_TwoHopGt]
    intro h
    exact lt_irrefl _ h.1
  have hdisj : Disjoint (TwoHopGt adj rank v) S := by
    rw [Finset.disjoint_left]
    intro w hwN hwS
    rw [mem_TwoHopGt] at hwN
    have hw3 := hS3 hwS
    rw [mem_ThreeHopGt] at hw3
    exact hw3.2.1 (Or.inr hwN.2)
  have hcard : (Seed adj rank v S).card =
      (TwoHopGt adj rank v ∪ S).card + 1 := by
    rw [Seed, Finset.card_insert_of_notMem]
    intro hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with h | h
    · exact hvN h
    · exact hvS h
  rw [hcard, Finset.card_union_of_disjoint hdisj]
  omega

/-- 目标 s-biplex 被某个枚举子图覆盖，且该子图规模 ≤ d2+s+1、枚举集合大小 ≤ s。 -/
theorem decomposition_covers_target
    (hsymm : ∀ x y, adj x y = true → adj y x = true)
    (hhet : ∀ x y, adj x y = true → side y ≠ side x)
    (rank : γ → ℕ) (hinj : ∀ x y, rank x = rank y → x = y)
    (s d2 : ℕ) (v : γ) (B : Finset γ)
    (hvB : v ∈ B)
    (hmin : ∀ w ∈ B, rank v ≤ rank w)
    (hB : IsBipU side adj s B)
    (hdiam : ∀ w ∈ B, w = v ∨ Hop12 adj v w ∨ Dist3 adj v w)
    (hN : (TwoHopGt adj rank v).card ≤ d2) :
    ∃ S : Finset γ, S ⊆ ThreeHopGt adj rank v ∧ S.card ≤ s ∧
      B ⊆ Seed adj rank v S ∧ (Seed adj rank v S).card ≤ d2 + s + 1 := by
  refine ⟨B ∩ ThreeHopGt adj rank v, ?_, ?_, ?_, ?_⟩
  · exact Finset.inter_subset_right
  · exact decomp_S_card_le side adj hsymm hhet rank s v B hvB hB
  · exact decomp_cover side adj hsymm hhet rank hinj v B hmin hdiam
  · have hvS : v ∉ B ∩ ThreeHopGt adj rank v := by
      intro h
      rw [Finset.mem_inter] at h
      rw [mem_ThreeHopGt] at h
      exact lt_irrefl _ h.2.1
    exact seed_card_le adj rank d2 s v (B ∩ ThreeHopGt adj rank v)
      hvS Finset.inter_subset_right hN
      (decomp_S_card_le side adj hsymm hhet rank s v B hvB hB)

/-- 所有大小不超过 s 的子集。 -/
noncomputable def SubsetsUpTo (A : Finset γ) (s : ℕ) : Finset (Finset γ) := by
  classical
  exact A.powerset.filter (fun S => S.card ≤ s)

@[simp] theorem mem_SubsetsUpTo (A : Finset γ) (s : ℕ) (S : Finset γ) :
    S ∈ SubsetsUpTo A s ↔ S ⊆ A ∧ S.card ≤ s := by
  classical
  simp [SubsetsUpTo]

/-- 枚举子集数按基数分层求和。 -/
theorem card_SubsetsUpTo (A : Finset γ) (s : ℕ) :
    (SubsetsUpTo A s).card =
      ∑ i ∈ Finset.range (s + 1), A.card.choose i := by
  classical
  have hunion : SubsetsUpTo A s =
      (Finset.range (s + 1)).biUnion (fun i => A.powersetCard i) := by
    ext S
    simp only [mem_SubsetsUpTo, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hsub, hcard⟩
      exact ⟨S.card, Nat.lt_succ_of_le hcard,
        Finset.mem_powersetCard.mpr ⟨hsub, rfl⟩⟩
    · rintro ⟨i, hi, hmem⟩
      rw [Finset.mem_powersetCard] at hmem
      exact ⟨hmem.1, by omega⟩
  rw [hunion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro i hi
    exact Finset.card_powersetCard i A
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro S hiS hjS
    rw [Finset.mem_powersetCard] at hiS hjS
    exact hij (by omega)

/-- 二项式和上界：∑_{i≤s} C(m,i) ≤ (m+1)^s。 -/
theorem sum_choose_le_pow (m s : ℕ) :
    ∑ i ∈ Finset.range (s + 1), m.choose i ≤ (m + 1) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
      calc ∑ i ∈ Finset.range (s + 1 + 1), m.choose i
          = (∑ i ∈ Finset.range (s + 1), m.choose i) + m.choose (s + 1) := by
              rw [Finset.sum_range_succ]
        _ ≤ (m + 1) ^ s + m ^ (s + 1) :=
              Nat.add_le_add ih (Nat.choose_le_pow m (s + 1))
        _ ≤ (m + 1) ^ s + m * (m + 1) ^ s := by
              apply Nat.add_le_add_left
              rw [pow_succ']
              exact Nat.mul_le_mul_left m
                (Nat.pow_le_pow_left (Nat.le_succ m) s)
        _ = (m + 1) * (m + 1) ^ s := by ring
        _ = (m + 1) ^ (s + 1) := by rw [pow_succ']

/-- 枚举子图数量界：不超过 (|N^3_>|+1)^s。 -/
theorem subsetsUpTo_card_le_pow (A : Finset γ) (s : ℕ) :
    (SubsetsUpTo A s).card ≤ (A.card + 1) ^ s := by
  rw [card_SubsetsUpTo]
  exact sum_choose_le_pow A.card s

/-- 若 |N^3_>|+1 ≤ d2*Δ，则枚举总数 ≤ (d2*Δ)^s。 -/
theorem decomposition_count_bound (A : Finset γ) (s d2 Δ : ℕ)
    (hA : A.card + 1 ≤ d2 * Δ) :
    (SubsetsUpTo A s).card ≤ (d2 * Δ) ^ s := by
  exact le_trans (subsetsUpTo_card_le_pow A s) (Nat.pow_le_pow_left hA s)


/-! ### γ_s 多项式：根存在性、上界与分支递推解 -/

/-- 特征多项式 x^{s+4} − 2x^{s+3} + x² − x + 1。 -/
def GammaPoly (s : ℕ) (x : ℝ) : ℝ :=
  x ^ (s + 4) - 2 * x ^ (s + 3) + x ^ 2 - x + 1

theorem gammaPoly_two (s : ℕ) : GammaPoly s 2 = 3 := by
  unfold GammaPoly
  have h : (2 : ℝ) ^ (s + 4) = 2 * 2 ^ (s + 3) := by
    rw [show s + 4 = (s + 3) + 1 by omega, pow_succ]; ring
  rw [h]
  ring

theorem gammaPoly_pos_of_two_le (s : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    0 < GammaPoly s x := by
  unfold GammaPoly
  have hx0 : 0 ≤ x := by linarith
  have hsplit : x ^ (s + 4) = x ^ (s + 3) * x := by
    rw [show s + 4 = (s + 3) + 1 by omega, pow_succ]
  have hpos1 : 0 ≤ x ^ (s + 3) * (x - 2) :=
    mul_nonneg (pow_nonneg hx0 _) (by linarith)
  have hpos2 : 0 < x ^ 2 - x + 1 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have heq : x ^ (s + 4) - 2 * x ^ (s + 3) + x ^ 2 - x + 1 =
      x ^ (s + 3) * (x - 2) + (x ^ 2 - x + 1) := by
    rw [hsplit]; ring
  rw [heq]
  linarith

theorem gammaPoly_factor (s : ℕ) (x : ℝ) :
    GammaPoly s x =
      (x - 1) * (x ^ (s + 3) -
        (∑ i ∈ Finset.range (s + 1), x ^ (i + 2)) - 1) := by
  induction s with
  | zero =>
      simp [GammaPoly]
      ring
  | succ s ih =>
      have hx4 : x ^ (s + 1 + 4) = x ^ (s + 3) * x ^ 2 := by
        rw [show s + 1 + 4 = s + 3 + 2 by omega, pow_add]
      have hx3 : x ^ (s + 1 + 3) = x ^ (s + 3) * x := by
        rw [show s + 1 + 3 = s + 3 + 1 by omega, pow_succ]
      have hsum : (∑ i ∈ Finset.range (s + 1 + 1), x ^ (i + 2))
          = (∑ i ∈ Finset.range (s + 1), x ^ (i + 2)) + x ^ (s + 3) := by
        rw [Finset.sum_range_succ]
      rw [GammaPoly] at ih ⊢
      rw [hx4, hx3, hsum]
      have hih4 : x ^ (s + 4) = x ^ (s + 3) * x := by
        rw [show s + 4 = (s + 3) + 1 by omega, pow_succ]
      rw [hih4] at ih
      have hstep :
          (x - 1) * (x ^ (s + 3) * x -
              ((∑ i ∈ Finset.range (s + 1), x ^ (i + 2)) + x ^ (s + 3)) - 1)
            = (x - 1) * (x ^ (s + 3) -
                (∑ i ∈ Finset.range (s + 1), x ^ (i + 2)) - 1)
              + (x - 1) * x ^ (s + 3) * (x - 2) := by ring
      rw [hstep, ← ih]
      ring

/-- 在 x = 1 + 1/(s+3) 处多项式严格为负。 -/
theorem gammaPoly_at_step_neg (s : ℕ) :
    GammaPoly s (1 + 1 / ((s : ℝ) + 3)) < 0 := by
  let t : ℝ := 1 / ((s : ℝ) + 3)
  let x : ℝ := 1 + t
  have hn3 : (3 : ℝ) ≤ (s : ℝ) + 3 := by
    have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    linarith
  have hn0 : 0 < (s : ℝ) + 3 := by linarith
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht : t ≤ 1 / 3 := by
    dsimp [t]
    exact one_div_le_one_div_of_le (by norm_num) hn3
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hpow : x ^ 3 ≤ x ^ (s + 3) := by
    apply pow_le_pow_right₀ hx1
    omega
  have h1t : 0 < 1 - t := by linarith
  have hsplit : GammaPoly s x = x ^ (s + 3) * (x - 2) + (x ^ 2 - x + 1) := by
    unfold GammaPoly
    have h : x ^ (s + 4) = x ^ (s + 3) * x := by
      rw [show s + 4 = (s + 3) + 1 by omega, pow_succ]
    rw [h]; ring
  have hx2 : x - 2 = -(1 - t) := by dsimp [x]; ring
  have hx2x1 : x ^ 2 - x + 1 = 1 + t + t ^ 2 := by dsimp [x]; ring
  have hmul : x ^ 3 * (1 - t) ≤ x ^ (s + 3) * (1 - t) :=
    mul_le_mul_of_nonneg_right hpow h1t.le
  have hpoly : 1 + t + t ^ 2 < (1 + t) ^ 3 * (1 - t) := by
    have ht2 : t ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
      apply pow_le_pow_left₀ ht0.le ht
    have ht3 : t ^ 3 ≤ (1 / 3 : ℝ) ^ 3 := by
      apply pow_le_pow_left₀ ht0.le ht
    have hdiff : (1 + t) ^ 3 * (1 - t) - (1 + t + t ^ 2)
        = t * (1 - t - 2 * t ^ 2 - t ^ 3) := by ring
    have hpos : 0 < 1 - t - 2 * t ^ 2 - t ^ 3 := by nlinarith
    have hprod : 0 < t * (1 - t - 2 * t ^ 2 - t ^ 3) := mul_pos ht0 hpos
    linarith
  have hx3 : x ^ 3 = (1 + t) ^ 3 := rfl
  have hle : GammaPoly s x ≤ -(x ^ 3 * (1 - t)) + (1 + t + t ^ 2) := by
    rw [hsplit, hx2, hx2x1]
    have hneg : x ^ (s + 3) * -(1 - t) = -(x ^ (s + 3) * (1 - t)) := by ring
    rw [hneg]
    linarith
  have hlt : -(x ^ 3 * (1 - t)) + (1 + t + t ^ 2) < 0 := by
    rw [hx3]
    linarith
  linarith

/-- 对任意 s，特征多项式在 (1,2) 中有实根。 -/
theorem gammaPoly_exists_zero_between (s : ℕ) :
    ∃ x : ℝ, 1 < x ∧ x < 2 ∧ GammaPoly s x = 0 := by
  let a : ℝ := 1 + 1 / ((s : ℝ) + 3)
  have ha1 : 1 < a := by
    dsimp [a]
    have : (0 : ℝ) < 1 / ((s : ℝ) + 3) := by positivity
    linarith
  have ha2 : a < 2 := by
    dsimp [a]
    have hge : (3 : ℝ) ≤ (s : ℝ) + 3 := by
      have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      linarith
    have hle : 1 / ((s : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hge
    linarith
  have hfa : GammaPoly s a < 0 := gammaPoly_at_step_neg s
  have hf2 : 0 < GammaPoly s 2 := by
    rw [gammaPoly_two]; norm_num
  have hcont : ContinuousOn (fun x : ℝ => GammaPoly s x) (Set.Icc a 2) := by
    unfold GammaPoly
    fun_prop
  have hsub := intermediate_value_Icc (le_of_lt ha2) hcont
  have hmem : (0 : ℝ) ∈ Set.Icc (GammaPoly s a) (GammaPoly s 2) :=
    ⟨le_of_lt hfa, le_of_lt hf2⟩
  obtain ⟨x, hxI, hx0⟩ := hsub hmem
  refine ⟨x, ?_, ?_, hx0⟩
  · have h := hxI.1; linarith
  · have hxle := hxI.2
    have hne : x ≠ 2 := by
      intro h
      have hval : GammaPoly s 2 = 0 := by simpa [h] using hx0
      rw [gammaPoly_two] at hval
      norm_num at hval
    exact lt_of_le_of_ne hxle hne

/-- 任何实根都严格小于 2。 -/
theorem gammaPoly_zero_lt_two (s : ℕ) {x : ℝ}
    (h : GammaPoly s x = 0) : x < 2 := by
  by_contra hx
  have hx2 : 2 ≤ x := le_of_not_gt hx
  have hpos := gammaPoly_pos_of_two_le s hx2
  linarith

/-- 幂特征恒等式：若 1<γ 且 γ 是特征多项式的根，则 γ^n 满足 Case 2 递推。 -/
theorem gammaPow_recurrence {s : ℕ} {γ : ℝ} (hγ1 : 1 < γ)
    (hroot : GammaPoly s γ = 0) :
    ∀ n, s + 3 ≤ n →
      γ ^ n = (∑ i ∈ Finset.range (s + 1), γ ^ (n - (i + 1))) +
        γ ^ (n - (s + 3)) := by
  have hfac := gammaPoly_factor s γ
  have hzero : (γ - 1) * (γ ^ (s + 3) -
      (∑ i ∈ Finset.range (s + 1), γ ^ (i + 2)) - 1) = 0 := by
    rw [← hfac]; exact hroot
  have hq : γ ^ (s + 3) -
      (∑ i ∈ Finset.range (s + 1), γ ^ (i + 2)) - 1 = 0 := by
    rcases mul_eq_zero.mp hzero with h | h
    · exfalso; linarith
    · exact h
  have hγs : γ ^ (s + 3) =
      (∑ i ∈ Finset.range (s + 1), γ ^ (i + 2)) + 1 := by linarith
  intro n hn
  let e : ℕ := n - (s + 3)
  have hne : s + 3 + e = n := by dsimp [e]; omega
  have hmul := congrArg (fun z : ℝ => z * γ ^ e) hγs
  have hleft : γ ^ (s + 3) * γ ^ e = γ ^ n := by
    rw [← pow_add, hne]
  have hsum_eq : (∑ i ∈ Finset.range (s + 1), γ ^ (e + i + 2)) =
      ∑ i ∈ Finset.range (s + 1), γ ^ (n - (i + 1)) := by
    rw [← Finset.sum_range_reflect (fun j => γ ^ (n - (j + 1))) (s + 1)]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Finset.mem_range] at hi
    congr 1
    dsimp [e]
    omega
  have hright : ((∑ i ∈ Finset.range (s + 1), γ ^ (i + 2)) + 1) * γ ^ e =
      (∑ i ∈ Finset.range (s + 1), γ ^ (n - (i + 1))) +
        γ ^ (n - (s + 3)) := by
    calc ((∑ i ∈ Finset.range (s + 1), γ ^ (i + 2)) + 1) * γ ^ e
        = (∑ i ∈ Finset.range (s + 1), γ ^ (i + 2)) * γ ^ e + γ ^ e := by
            rw [add_mul, one_mul]
      _ = (∑ i ∈ Finset.range (s + 1), γ ^ (i + 2) * γ ^ e) + γ ^ e := by
            rw [Finset.sum_mul]
      _ = (∑ i ∈ Finset.range (s + 1), γ ^ (e + i + 2)) + γ ^ e := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [← pow_add]
            congr 1
            omega
      _ = (∑ i ∈ Finset.range (s + 1), γ ^ (n - (i + 1))) +
            γ ^ (n - (s + 3)) := by
            rw [hsum_eq]
  calc γ ^ n = γ ^ (s + 3) * γ ^ e := hleft.symm
    _ = ((∑ i ∈ Finset.range (s + 1), γ ^ (i + 2)) + 1) * γ ^ e := by
        rw [hγs]
    _ = (∑ i ∈ Finset.range (s + 1), γ ^ (n - (i + 1))) +
          γ ^ (n - (s + 3)) := hright

/-- Case 2 分支递推：T(n) ≤ Σ_{i=1}^{s+1} T(n-i) + T(n-s-3)。 -/
def BranchRec (s : ℕ) (T : ℕ → ℝ) : Prop :=
  ∀ n, s + 3 ≤ n →
    T n ≤ (∑ i ∈ Finset.range (s + 1), T (n - (i + 1))) +
      T (n - (s + 3))

/-- 若递推的初值受 γ^k 控制，则归纳得 T(n) ≤ γ^n。 -/
theorem recurrence_le_gamma_pow {s : ℕ} {γ : ℝ} (hγ1 : 1 < γ)
    (hroot : GammaPoly s γ = 0) {T : ℕ → ℝ} (hrec : BranchRec s T)
    (hbase : ∀ n < s + 3, T n ≤ γ ^ n) :
    ∀ n, T n ≤ γ ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < s + 3
    · exact hbase n hn
    · have hn' : s + 3 ≤ n := le_of_not_gt hn
      have hstep := hrec n hn'
      have hsum : (∑ i ∈ Finset.range (s + 1), T (n - (i + 1)))
          ≤ ∑ i ∈ Finset.range (s + 1), γ ^ (n - (i + 1)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        exact ih (n - (i + 1)) (by omega)
      have hlast : T (n - (s + 3)) ≤ γ ^ (n - (s + 3)) := by
        exact ih (n - (s + 3)) (by omega)
      calc T n ≤ (∑ i ∈ Finset.range (s + 1), T (n - (i + 1))) +
            T (n - (s + 3)) := hstep
        _ ≤ (∑ i ∈ Finset.range (s + 1), γ ^ (n - (i + 1))) +
            γ ^ (n - (s + 3)) := by
              exact add_le_add hsum hlast
        _ = γ ^ n := (gammaPow_recurrence hγ1 hroot n hn').symm

/-- 所有顶点的枚举子图总数界：n·(d2Δ)^s。 -/
theorem total_decomposition_count_bound
    (rank : γ → ℕ) (s d2 Δ : ℕ)
    (hN : ∀ v : γ, (ThreeHopGt adj rank v).card + 1 ≤ d2 * Δ) :
    (∑ v : γ, (SubsetsUpTo (ThreeHopGt adj rank v) s).card) ≤
      Fintype.card γ * (d2 * Δ) ^ s := by
  calc (∑ v : γ, (SubsetsUpTo (ThreeHopGt adj rank v) s).card)
      ≤ ∑ _v : γ, (d2 * Δ) ^ s := by
        apply Finset.sum_le_sum
        intro v hv
        exact decomposition_count_bound (ThreeHopGt adj rank v) s d2 Δ (hN v)
    _ = Fintype.card γ * (d2 * Δ) ^ s := by
        simp [Finset.sum_const, nsmul_eq_mul]


/-! ### 抽象 MVBPF 搜索状态、BR1/BR2 分支与终止性 -/

/-- 搜索状态 (P, C, X)：部分解、候选集、排除集。 -/
structure State (γ : Type) where
  P : Finset γ
  C : Finset γ
  X : Finset γ

/-- 状态不变量：P、C、X 两两不交。 -/
def StateInv (st : State γ) : Prop :=
  st.P ∩ st.C = ∅ ∧ st.P ∩ st.X = ∅ ∧ st.C ∩ st.X = ∅

/-- 目标解 B 被状态覆盖：P ⊆ B ⊆ P ∪ C 且 B ∩ X = ∅。 -/
def Covers (B : Finset γ) (st : State γ) : Prop :=
  st.P ⊆ B ∧ B ⊆ st.P ∪ st.C ∧ ∀ x ∈ B, x ∉ st.X

/-- BR2 排除分支：u_p 从 C 移入 X。 -/
def br2Exclude (st : State γ) (up : γ) : State γ :=
  { P := st.P, C := st.C.erase up, X := insert up st.X }

/-- BR2 包含分支：u_p 从 C 移入 P。 -/
def br2Include (st : State γ) (up : γ) : State γ :=
  { P := insert up st.P, C := st.C.erase up, X := st.X }

/-- BR1 的一支（对应伪代码 680–684 行）：
    前 s' 个前缀分支之一，或最后“全部反邻居移出 C”的分支。
    当 s'=0 时只保留首支 pre=[] 与末支，忠实于伪代码首尾两次调用。 -/
def BR1Branch (s' : ℕ) (P C X : Finset γ) (l : List γ) (st' : State γ) : Prop :=
  (∃ pre u post, l = pre ++ u :: post ∧ pre.length < max 1 s' ∧
      st' = { P := P ∪ pre.toFinset,
              C := C \ (pre ++ [u]).toFinset,
              X := insert u X })
  ∨
  st' = { P := P ∪ (l.take s').toFinset,
          C := C \ l.toFinset,
          X := X ∪ (l.drop s').toFinset }

/-- 一步合法分支（BR1 或 BR2；剪枝规则不在此关系内，另行建模）。 -/
inductive Child (s : ℕ) (side : γ → Bool) (adj : γ → γ → Bool) :
    State γ → State γ → Prop
  | br1 {st st' : State γ} {up : γ} (l : List γ)
      (hup : up ∈ st.P)
      (hl : l.Nodup)
      (hlC : l.toFinset = AntiSet side adj st.C up)
      (hanti : s < (AntiSet side adj (st.P ∪ st.C) up).card)
      (hP : (AntiSet side adj st.P up).card ≤ s)
      (hne : l ≠ [])
      (hbranch : BR1Branch (s - (AntiSet side adj st.P up).card)
        st.P st.C st.X l st') :
      Child s side adj st st'
  | br2 {st st' : State γ} {up : γ}
      (hup : up ∈ st.C)
      (hchoice : st' = br2Exclude st up ∨ st' = br2Include st up) :
      Child s side adj st st'

/-- BR1 任一支都严格减小候选集 C 的基数。 -/
theorem child_br1_C_card_lt
    {s : ℕ} {st st' : State γ} {up : γ} {l : List γ}
    (hlC : l.toFinset = AntiSet side adj st.C up)
    (hne : l ≠ [])
    (hbranch : BR1Branch (s - (AntiSet side adj st.P up).card)
      st.P st.C st.X l st') :
    st'.C.card < st.C.card := by
  have hsub : ∀ x ∈ l, x ∈ st.C := by
    intro x hx
    have hx' : x ∈ l.toFinset := List.mem_toFinset.mpr hx
    rw [hlC] at hx'
    exact (Finset.mem_filter.mp hx').1
  have hsubF : l.toFinset ⊆ st.C := by
    intro x hx; exact hsub x (List.mem_toFinset.mp hx)
  rcases hbranch with ⟨pre, u, post, heq, hlen, rfl⟩ | rfl
  · have hpre_sub : (pre ++ [u]).toFinset ⊆ st.C := by
      intro x hx
      rw [List.mem_toFinset] at hx
      apply hsub x
      rw [heq]
      simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hx
      simp only [List.mem_append, List.mem_cons] at ⊢
      rcases hx with hx | hx
      · exact Or.inl hx
      · rcases hx with rfl | hx
        · exact Or.inr (Or.inl rfl)
        · exact False.elim (List.not_mem_nil hx)
    have hpos : 0 < (pre ++ [u]).toFinset.card := by
      apply Finset.card_pos.mpr
      exact ⟨u, by simp⟩
    have hinter : st.C ∩ (pre ++ [u]).toFinset = (pre ++ [u]).toFinset :=
      Finset.inter_eq_right.mpr hpre_sub
    have hcard := Finset.card_sdiff_of_subset hpre_sub
    have hle := Finset.card_le_card hpre_sub
    change (st.C \ (pre ++ [u]).toFinset).card < st.C.card
    rw [hcard]
    omega
  · have hpos : 0 < l.toFinset.card := by
      apply Finset.card_pos.mpr
      rw [List.toFinset_nonempty_iff]
      exact hne
    have hinter : st.C ∩ l.toFinset = l.toFinset :=
      Finset.inter_eq_right.mpr hsubF
    have hcard := Finset.card_sdiff_of_subset hsubF
    have hle := Finset.card_le_card hsubF
    change (st.C \ l.toFinset).card < st.C.card
    rw [hcard]
    omega

/-- 任一步合法分支都严格减小候选集 C。 -/
theorem child_C_card_lt {s : ℕ} {st st' : State γ}
    (h : Child s side adj st st') : st'.C.card < st.C.card := by
  cases h with
  | br1 l hup hl hlC hanti hP hne hbranch =>
      exact child_br1_C_card_lt (side := side) (adj := adj) (s := s) hlC hne hbranch
  | br2 hup hchoice =>
      rcases hchoice with h | h
      · rw [h]
        simp only [br2Exclude]
        rw [Finset.card_erase_of_mem hup]
        have hpos : 0 < st.C.card := Finset.card_pos.mpr ⟨_, hup⟩
        omega
      · rw [h]
        simp only [br2Include]
        rw [Finset.card_erase_of_mem hup]
        have hpos : 0 < st.C.card := Finset.card_pos.mpr ⟨_, hup⟩
        omega

/-- 不存在无限分支链：C 的基数严格递减给出终止性。 -/
theorem no_infinite_child_chain (s : ℕ) :
    ¬ ∃ f : ℕ → State γ, ∀ i, Child s side adj (f i) (f (i + 1)) := by
  rintro ⟨f, hf⟩
  have hdec : ∀ i, (f (i + 1)).C.card < (f i).C.card :=
    fun i => child_C_card_lt (side := side) (adj := adj) (hf i)
  have hmono : ∀ i, (f i).C.card + i ≤ (f 0).C.card := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => have := hdec i; omega
  have := hmono ((f 0).C.card + 1)
  omega

/-- BR2 的包含分支保持覆盖关系。 -/
theorem covers_br2_include {B : Finset γ} {st : State γ} {up : γ}
    (hcov : Covers B st) (hupB : up ∈ B) :
    Covers B (br2Include st up) := by
  rcases hcov with ⟨hP, hPC, hX⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [br2Include] at hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hupB
    · exact hP hx
  · intro x hx
    have hx' := hPC hx
    simp only [br2Include, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    rw [Finset.mem_union] at hx'
    rcases hx' with hxP | hxC
    · exact Or.inl (Or.inr hxP)
    · by_cases hxu : x = up
      · exact Or.inl (Or.inl hxu)
      · exact Or.inr ⟨hxu, hxC⟩
  · intro x hx
    rw [br2Include]
    exact hX x hx


/-- BR2 的排除分支保持覆盖关系。 -/
theorem covers_br2_exclude {B : Finset γ} {st : State γ} {up : γ}
    (hcov : Covers B st) (hupB : up ∉ B) :
    Covers B (br2Exclude st up) := by
  rcases hcov with ⟨hP, hPC, hX⟩
  refine ⟨hP, ?_, ?_⟩
  · intro x hx
    have hx' := hPC hx
    simp only [br2Exclude, Finset.mem_union, Finset.mem_erase]
    rw [Finset.mem_union] at hx'
    rcases hx' with hxP | hxC
    · exact Or.inl hxP
    · by_cases hxu : x = up
      · exact False.elim (hupB (hxu ▸ hx))
      · exact Or.inr ⟨hxu, hxC⟩
  · intro x hx
    simp only [br2Exclude, Finset.mem_insert, not_or]
    exact ⟨fun hxu => hupB (hxu ▸ hx), hX x hx⟩

/-- 候选集反邻居在 B 中的数量界：|B∩Anti_C(up)| ≤ s - |Anti_P(up)|。 -/
theorem anti_split_card_le {s : ℕ} {st : State γ} {B : Finset γ} {up : γ}
    (hB : IsBipU side adj s B) (hPsub : st.P ⊆ B)
    (hPC : st.P ∩ st.C = ∅) (hupP : up ∈ st.P) :
    (AntiSet side adj st.P up).card +
      (B ∩ AntiSet side adj st.C up).card ≤ s := by
  let A := AntiSet side adj B up
  have h1 : AntiSet side adj st.P up ⊆ A := by
    intro x hx
    change x ∈ AntiSet side adj B up
    simp only [AntiSet, Finset.mem_filter] at hx ⊢
    exact ⟨hPsub hx.1, hx.2⟩
  have h2 : B ∩ AntiSet side adj st.C up ⊆ A := by
    intro x hx
    rw [Finset.mem_inter] at hx
    change x ∈ AntiSet side adj B up
    simp only [AntiSet, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.2⟩
  have hdisj : Disjoint (AntiSet side adj st.P up)
      (B ∩ AntiSet side adj st.C up) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_inter] at hx2
    simp only [AntiSet, Finset.mem_filter] at hx1 hx2
    have hxP : x ∈ st.P := hx1.1
    have hxC : x ∈ st.C := hx2.2.1
    have hmem : x ∈ st.P ∩ st.C := Finset.mem_inter.mpr ⟨hxP, hxC⟩
    rw [hPC] at hmem
    exact Finset.notMem_empty x hmem
  have hunion : (AntiSet side adj st.P up ∪
      (B ∩ AntiSet side adj st.C up)).card ≤ A.card := by
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact h1 hx
    · exact h2 hx
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  exact le_trans hunion (hB up (hPsub hupP))

/-- 列表分解：要么所有元素都在 B 中，要么在第一个不属于 B 的元素处切开。 -/
theorem list_exists_split_of_not_subset (l : List γ) (B : Finset γ) :
    l.toFinset ⊆ B ∨
      ∃ pre u post, l = pre ++ u :: post ∧ (∀ x ∈ pre, x ∈ B) ∧ u ∉ B := by
  induction l with
  | nil => left; simp
  | cons u rest ih =>
      by_cases hu : u ∈ B
      · rcases ih with hsub | ⟨pre, v, post, heq, hpre, hv⟩
        · left
          intro x hx
          rw [List.mem_toFinset] at hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hu
          · exact hsub (List.mem_toFinset.mpr hx)
        · right
          refine ⟨u :: pre, v, post, ?_, ?_, hv⟩
          · rw [heq]; rfl
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hu
            · exact hpre x hx
      · right
        refine ⟨[], u, rest, rfl, ?_, hu⟩
        simp

/-- BR1 的任一分支都能覆盖目标解 B（分支完备性）。 -/
theorem covers_br1
    {s : ℕ} {st : State γ} {B : Finset γ} {up : γ} {l : List γ}
    (hcov : Covers B st) (hinv : StateInv st)
    (hB : IsBipU side adj s B)
    (hup : up ∈ st.P)
    (hl : l.Nodup)
    (hlC : l.toFinset = AntiSet side adj st.C up)
    (hanti : s < (AntiSet side adj (st.P ∪ st.C) up).card)
    (hPcard : (AntiSet side adj st.P up).card ≤ s)
    (hne : l ≠ []) :
    ∃ st' : State γ,
      BR1Branch (s - (AntiSet side adj st.P up).card)
        st.P st.C st.X l st' ∧ Covers B st' := by
  let a := (AntiSet side adj st.P up).card
  let s' := s - a
  have hbound : (B ∩ l.toFinset).card ≤ s' := by
    have hsplit := anti_split_card_le (side := side) (adj := adj) (s := s)
      (st := st) (B := B) (up := up) hB hcov.1 hinv.1 hup
    have hset : B ∩ l.toFinset = B ∩ AntiSet side adj st.C up := by rw [hlC]
    rw [hset]
    dsimp [s', a]
    omega
  rcases list_exists_split_of_not_subset l B with hsubB | ⟨pre, u, post, heq, hpreB, huB⟩
  · -- 全部 l 元素在 B 中：末支覆盖
    have hlen_le : l.length ≤ s' := by
      have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl
      have hinter : B ∩ l.toFinset = l.toFinset :=
        Finset.inter_eq_right.mpr hsubB
      have h := hbound
      rw [hinter] at h
      omega
    have htake : l.take s' = l := List.take_of_length_le hlen_le
    have hdrop : l.drop s' = [] := List.drop_eq_nil_of_le hlen_le
    refine ⟨{ P := st.P ∪ (l.take s').toFinset,
              C := st.C \ l.toFinset,
              X := st.X ∪ (l.drop s').toFinset }, ?_, ?_⟩
    · right; rfl
    · refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_union] at hx
        rcases hx with hxP | hxT
        · exact hcov.1 hxP
        · rw [htake, List.mem_toFinset] at hxT
          exact hsubB (List.mem_toFinset.mpr hxT)
      · intro x hx
        have hx' := hcov.2.1 hx
        simp only [Finset.mem_union, Finset.mem_sdiff]
        rw [Finset.mem_union] at hx'
        rcases hx' with hxP | hxC
        · exact Or.inl (Or.inl hxP)
        · by_cases hxl : x ∈ l.toFinset
          · have hxt : x ∈ (l.take s').toFinset := by
              rw [htake]; exact hxl
            exact Or.inl (Or.inr hxt)
          · exact Or.inr ⟨hxC, hxl⟩
      · intro x hx
        have hxX := hcov.2.2 x hx
        simp only [Finset.mem_union, not_or]
        refine ⟨hxX, ?_⟩
        rw [hdrop]
        simp
  · -- 在第一个不属于 B 的 u 处切开
    have hl_nd : (pre ++ u :: post).Nodup := by rwa [← heq]
    have hnd_split := List.nodup_append.mp hl_nd
    have hpre_nd : pre.Nodup := hnd_split.1
    have hdisj_pre : ∀ x ∈ pre, ∀ y ∈ u :: post, x ≠ y := hnd_split.2.2
    have hpre_sub : pre.toFinset ⊆ B ∩ l.toFinset := by
      intro x hx
      rw [List.mem_toFinset] at hx
      refine Finset.mem_inter.mpr ⟨hpreB x hx, ?_⟩
      rw [List.mem_toFinset, heq]
      simp [hx]
    have hpre_card : pre.toFinset.card = pre.length :=
      List.toFinset_card_of_nodup hpre_nd
    have hpre_len_le : pre.length ≤ s' := by
      have hle := Finset.card_le_card hpre_sub
      omega
    by_cases hlen : pre.length < max 1 s'
    · -- 前缀分支：pre 移入 P，u 移入 X
      refine ⟨{ P := st.P ∪ pre.toFinset,
                C := st.C \ (pre ++ [u]).toFinset,
                X := insert u st.X }, ?_, ?_⟩
      · left
        exact ⟨pre, u, post, heq, hlen, rfl⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_union] at hx
          rcases hx with hxP | hxPre
          · exact hcov.1 hxP
          · rw [List.mem_toFinset] at hxPre
            exact hpreB x hxPre
        · intro x hx
          have hx' := hcov.2.1 hx
          simp only [Finset.mem_union, Finset.mem_sdiff]
          rw [Finset.mem_union] at hx'
          rcases hx' with hxP | hxC
          · exact Or.inl (Or.inl hxP)
          · by_cases hxS : x ∈ (pre ++ [u]).toFinset
            · rw [List.mem_toFinset] at hxS
              simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hxS
              rcases hxS with hxPre | hxRest
              · exact Or.inl (Or.inr (List.mem_toFinset.mpr hxPre))
              · rcases hxRest with rfl | hxNil
                · exact False.elim (huB hx)
                · exact False.elim (List.not_mem_nil hxNil)
            · exact Or.inr ⟨hxC, hxS⟩
        · intro x hx
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun hxu => huB (hxu ▸ hx), hcov.2.2 x hx⟩
    · -- 否则 pre 已含 s' 个 B 元素，只能走末支
      have hge : max 1 s' ≤ pre.length := le_of_not_gt hlen
      have hs'0 : s' ≠ 0 := by
        intro h0
        rw [h0] at hge
        simp at hge
        omega
      have hmax : max 1 s' = s' := by
        apply max_eq_right
        exact Nat.one_le_iff_ne_zero.mpr hs'0
      have hs'_len : s' = pre.length := by
        rw [hmax] at hge
        omega
      have hset_eq : pre.toFinset = B ∩ l.toFinset := by
        apply Finset.eq_of_subset_of_card_le hpre_sub
        rw [hpre_card, ← hs'_len]
        exact hbound
      have htake : l.take s' = pre := by
        rw [heq, hs'_len]
        exact List.take_left
      have hdrop : l.drop s' = u :: post := by
        rw [heq, hs'_len]
        exact List.drop_left
      have hnotB : ∀ x ∈ u :: post, x ∉ B := by
        intro x hxpost hxB
        have hxmem : x ∈ B ∩ l.toFinset := by
          refine Finset.mem_inter.mpr ⟨hxB, ?_⟩
          rw [List.mem_toFinset, heq]
          simp [hxpost]
        have hxpre_to : x ∈ pre.toFinset := by
          rw [hset_eq]; exact hxmem
        have hxpre : x ∈ pre := List.mem_toFinset.mp hxpre_to
        exact hdisj_pre x hxpre x hxpost rfl
      refine ⟨{ P := st.P ∪ (l.take s').toFinset,
                C := st.C \ l.toFinset,
                X := st.X ∪ (l.drop s').toFinset }, ?_, ?_⟩
      · right; rfl
      · refine ⟨?_, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_union] at hx
          rcases hx with hxP | hxT
          · exact hcov.1 hxP
          · rw [htake, List.mem_toFinset] at hxT
            exact hpreB x hxT
        · intro x hx
          have hx' := hcov.2.1 hx
          simp only [Finset.mem_union, Finset.mem_sdiff]
          rw [Finset.mem_union] at hx'
          rcases hx' with hxP | hxC
          · exact Or.inl (Or.inl hxP)
          · by_cases hxl : x ∈ l.toFinset
            · have hxt : x ∈ (l.take s').toFinset := by
                rw [htake]
                have hxmem : x ∈ B ∩ l.toFinset :=
                  Finset.mem_inter.mpr ⟨hx, hxl⟩
                have hxpre_to : x ∈ pre.toFinset := by
                  rw [hset_eq]; exact hxmem
                exact List.mem_toFinset.mpr (List.mem_toFinset.mp hxpre_to)
              exact Or.inl (Or.inr hxt)
            · exact Or.inr ⟨hxC, hxl⟩
        · intro x hx
          have hxX := hcov.2.2 x hx
          simp only [Finset.mem_union, not_or]
          refine ⟨hxX, ?_⟩
          rw [hdrop]
          intro hxpost_to
          exact hnotB x (List.mem_toFinset.mp hxpost_to) hx


/-- top-k 表模型：T 是 seen 中不超过 k 个的最大解（允许并列；不足 k 时 T=seen）。 -/
def TopK (k : ℕ) (seen T : Finset (Finset γ)) : Prop :=
  T ⊆ seen ∧ T.card ≤ k ∧
  (T.card < k → seen ⊆ T) ∧
  (∀ A ∈ seen, A ∉ T → ∀ B ∈ T, A.card ≤ B.card)

/-- PR2 剪枝安全：表已满 k 且表内每个解都不小于 M，则任何 |A|≤M 的新解不改变 top-k。 -/
theorem topK_prune {k : ℕ} {seen T : Finset (Finset γ)} {A : Finset γ} {M : ℕ}
    (hT : TopK k seen T) (hcard : T.card = k)
    (hmin : ∀ B ∈ T, M ≤ B.card) (hA : A.card ≤ M) :
    TopK k (insert A seen) T := by
  rcases hT with ⟨hsub, hcardle, hlt, hord⟩
  refine ⟨?_, hcardle, ?_, ?_⟩
  · intro X hX
    exact Finset.mem_insert_of_mem (hsub hX)
  · intro h
    omega
  · intro X hX hXnot B hB
    rw [Finset.mem_insert] at hX
    rcases hX with rfl | hXseen
    · exact le_trans hA (hmin B hB)
    · exact hord X hXseen hXnot B hB

/-- PR2 对整个被剪子树的安全：所有被跳过解 |A|≤M 时 top-k 表保持不变。 -/
theorem topK_prune_many {k : ℕ} {seen T skipped : Finset (Finset γ)} {M : ℕ}
    (hT : TopK k seen T) (hcard : T.card = k)
    (hmin : ∀ B ∈ T, M ≤ B.card)
    (hskip : ∀ A ∈ skipped, A.card ≤ M) :
    TopK k (seen ∪ skipped) T := by
  rcases hT with ⟨hsub, hcardle, hlt, hord⟩
  refine ⟨?_, hcardle, ?_, ?_⟩
  · intro X hX
    exact Finset.mem_union_left _ (hsub hX)
  · intro h
    omega
  · intro X hX hXnot B hB
    rw [Finset.mem_union] at hX
    rcases hX with hXseen | hXskip
    · exact hord X hXseen hXnot B hB
    · exact le_trans (hskip X hXskip) (hmin B hB)

/-- 表未满时插入新解仍保持 TopK。 -/
theorem topK_insert_nonfull {k : ℕ} {seen T : Finset (Finset γ)} {A : Finset γ}
    (hT : TopK k seen T) (hcard : T.card < k) (hA : A ∉ seen) :
    TopK k (insert A seen) (insert A T) := by
  have hseenT : seen = T :=
    Finset.Subset.antisymm (hT.2.2.1 hcard) hT.1
  subst T
  have hA' : A ∉ seen := hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X hX
    exact hX
  · rw [Finset.card_insert_of_notMem hA']
    omega
  · intro _ X hX
    exact hX
  · intro X hX hXnot
    exact False.elim (hXnot hX)

/-- 空表是空已见集的 top-k。 -/
theorem topK_empty (k : ℕ) : TopK k (∅ : Finset (Finset γ)) ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- 任意 Finset 都存在一个无重复列表作为其枚举。 -/
theorem exists_nodup_list_toFinset (A : Finset γ) :
    ∃ l : List γ, l.Nodup ∧ l.toFinset = A := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨l, hl, hto⟩ := ih
      refine ⟨a :: l, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨?_, hl⟩
        intro hmem
        have hmem' : a ∈ l.toFinset := List.mem_toFinset.mpr hmem
        rw [hto] at hmem'
        exact ha hmem'
      · simp [hto]

/-- 反邻居集对并集可加分解为两个反邻居集之并。 -/
theorem anti_union_eq (S T : Finset γ) (x : γ) :
    AntiSet side adj (S ∪ T) x =
      AntiSet side adj S x ∪ AntiSet side adj T x := by
  ext w
  simp only [AntiSet, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hw, h1, h2⟩
    rcases hw with hw | hw
    · exact Or.inl ⟨hw, h1, h2⟩
    · exact Or.inr ⟨hw, h1, h2⟩
  · rintro (⟨hw, h1, h2⟩ | ⟨hw, h1, h2⟩)
    · exact ⟨Or.inl hw, h1, h2⟩
    · exact ⟨Or.inr hw, h1, h2⟩

/-- 只要 BR1 或 BR2 的触发条件成立，就存在一个覆盖目标解 B 的合法子分支。 -/
theorem exists_child_covering
    {s : ℕ} {st : State γ} {B : Finset γ}
    (hcov : Covers B st) (hinv : StateInv st) (hB : IsBipU side adj s B)
    (hbr : (∃ up ∈ st.P, (AntiSet side adj st.P up).card ≤ s ∧
              s < (AntiSet side adj (st.P ∪ st.C) up).card) ∨ st.C.Nonempty) :
    ∃ st' : State γ, Child s side adj st st' ∧ Covers B st' := by
  rcases hbr with ⟨up, hup, hPcard, hanti⟩ | hCne
  · have hnonempty : (AntiSet side adj st.C up).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hunion := anti_union_eq (side := side) (adj := adj)
        (S := st.P) (T := st.C) up
      have hle : (AntiSet side adj (st.P ∪ st.C) up).card ≤
          (AntiSet side adj st.P up).card + (AntiSet side adj st.C up).card := by
        rw [hunion]
        exact Finset.card_union_le _ _
      rw [hne, Finset.card_empty, add_zero] at hle
      omega
    obtain ⟨l, hl, hlC⟩ := exists_nodup_list_toFinset (AntiSet side adj st.C up)
    have hlne : l ≠ [] := by
      intro h
      have hne := hnonempty
      rw [← hlC, h] at hne
      simpa using hne
    obtain ⟨st', hbranch, hcov'⟩ := covers_br1 (side := side) (adj := adj)
      hcov hinv hB hup hl hlC hanti hPcard hlne
    refine ⟨st', ?_, hcov'⟩
    exact Child.br1 (side := side) (adj := adj) l hup hl hlC hanti hPcard hlne hbranch
  · rcases hCne with ⟨up, hup⟩
    by_cases hupB : up ∈ B
    · refine ⟨br2Include st up, ?_, covers_br2_include hcov hupB⟩
      exact Child.br2 (side := side) (adj := adj) hup (Or.inr rfl)
    · refine ⟨br2Exclude st up, ?_, covers_br2_exclude hcov hupB⟩
      exact Child.br2 (side := side) (adj := adj) hup (Or.inl rfl)

/-- FastMVBP 分解阶段初始状态（对应伪代码 MVBPD 中 MVBPF 的初值）。 -/
noncomputable def fastInitial (rank : γ → ℕ) (v : γ) (S : Finset γ) : State γ :=
  { P := insert v S,
    C := TwoHopGt adj rank v,
    X := (Finset.univ.filter fun w => rank w < rank v) ∪
      (ThreeHopGt adj rank v \ S) }

/-- 取 S = B ∩ N^3_> 时，分解初始状态覆盖目标解且满足两两不交不变量。 -/
theorem decomposition_initial_state
    (hsymm : ∀ x y, adj x y = true → adj y x = true)
    (hhet : ∀ x y, adj x y = true → side y ≠ side x)
    (rank : γ → ℕ) (hinj : ∀ x y, rank x = rank y → x = y)
    (s : ℕ) (v : γ) (B : Finset γ)
    (hvB : v ∈ B)
    (hmin : ∀ w ∈ B, rank v ≤ rank w)
    (hB : IsBipU side adj s B)
    (hdiam : ∀ w ∈ B, w = v ∨ Hop12 adj v w ∨ Dist3 adj v w) :
    let S := B ∩ ThreeHopGt adj rank v
    Covers B (fastInitial adj rank v S) ∧ StateInv (fastInitial adj rank v S) := by
  intro S
  have hcover := decomp_cover side adj hsymm hhet rank hinj v B hmin hdiam
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [fastInitial, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hvB
      · exact (Finset.mem_inter.mp hx).1
    · intro x hx
      have hxseed := hcover hx
      simp only [Seed, fastInitial, Finset.mem_union, Finset.mem_insert] at hxseed ⊢
      tauto
    · intro x hx hxX
      rw [fastInitial] at hxX
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at hxX
      rcases hxX with hprior | ⟨h3, hnotS⟩
      · simp only [Finset.mem_univ, true_and] at hprior
        have hle := hmin x hx
        omega
      · have hxS : x ∈ S := Finset.mem_inter.mpr ⟨hx, h3⟩
        exact hnotS hxS
  · refine ⟨?_, ?_, ?_⟩
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_inter] at hx
      rcases hx with ⟨hxP, hxC⟩
      simp only [fastInitial, Finset.mem_insert] at hxP hxC
      rcases hxP with rfl | hxS
      · rw [mem_TwoHopGt] at hxC
        exact lt_irrefl _ hxC.1
      · have hxS' : x ∈ ThreeHopGt adj rank v := (Finset.mem_inter.mp hxS).2
        rw [mem_TwoHopGt] at hxC
        rw [mem_ThreeHopGt] at hxS'
        exact hxS'.2.1 (Or.inr hxC.2)
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_inter] at hx
      rcases hx with ⟨hxP, hxX⟩
      simp only [fastInitial, Finset.mem_insert] at hxP
      rw [fastInitial] at hxX
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at hxX
      rcases hxP with rfl | hxS
      · rcases hxX with hprior | ⟨h3, hnotS⟩
        · simp only [Finset.mem_univ, true_and] at hprior
          exact lt_irrefl _ hprior
        · rw [mem_ThreeHopGt] at h3
          exact lt_irrefl _ h3.1
      · rcases hxX with hprior | ⟨h3, hnotS⟩
        · have hxSB : x ∈ B := (Finset.mem_inter.mp hxS).1
          have hle := hmin x hxSB
          simp only [Finset.mem_univ, true_and] at hprior
          omega
        · exact hnotS hxS
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_inter] at hx
      rcases hx with ⟨hxC, hxX⟩
      rw [fastInitial] at hxX
      simp only [fastInitial, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at hxX hxC
      rw [mem_TwoHopGt] at hxC
      rcases hxX with hprior | ⟨h3, hnotS⟩
      · simp only [Finset.mem_univ, true_and] at hprior
        omega
      · rw [mem_ThreeHopGt] at h3
        exact h3.2.1 (Or.inr hxC.2)


/-- BR1 任一支保持 P、C、X 两两不交不变量。 -/
theorem br1Branch_preserves_StateInv
    {s' : ℕ} {P C X : Finset γ} {l : List γ} {st' : State γ}
    (hinv : StateInv { P := P, C := C, X := X })
    (hl : l.Nodup)
    (hsub : l.toFinset ⊆ C)
    (hbranch : BR1Branch s' P C X l st') :
    StateInv st' := by
  rcases hinv with ⟨hPC, hPX, hCX⟩
  rcases hbranch with ⟨pre, u, post, heq, hlen, rfl⟩ | rfl
  · -- 前缀分支
    have hl_nd : (pre ++ u :: post).Nodup := by rwa [← heq]
    have hnd := List.nodup_append.mp hl_nd
    have hdisj : ∀ a ∈ pre, ∀ b ∈ u :: post, a ≠ b := hnd.2.2
    have huC : u ∈ C := by
      apply hsub
      rw [List.mem_toFinset, heq]
      simp
    refine ⟨?_, ?_, ?_⟩
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hx
      rcases hx with ⟨(hxP | hxPre), hxC, hxnotPrefix⟩
      · have : x ∈ P ∩ C := Finset.mem_inter.mpr ⟨hxP, hxC⟩
        rw [hPC] at this; exact Finset.notMem_empty x this
      · rw [List.mem_toFinset] at hxPre
        have hxpref : x ∈ (pre ++ [u]).toFinset := by
          apply List.mem_toFinset.mpr
          simp [hxPre]
        exact hxnotPrefix hxpref
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_inter, Finset.mem_union, Finset.mem_insert] at hx
      rcases hx with ⟨hx1, hx2⟩
      rcases hx1 with hxP | hxPre
      · rcases hx2 with hxu | hxX
        · have hxCx : x ∈ C := by rw [hxu]; exact huC
          have : x ∈ P ∩ C := Finset.mem_inter.mpr ⟨hxP, hxCx⟩
          rw [hPC] at this; exact Finset.notMem_empty x this
        · have : x ∈ P ∩ X := Finset.mem_inter.mpr ⟨hxP, hxX⟩
          rw [hPX] at this; exact Finset.notMem_empty x this
      · rcases hx2 with hxu | hxX
        · rw [List.mem_toFinset] at hxPre
          exact hdisj x hxPre u (by simp) hxu
        · rw [List.mem_toFinset] at hxPre
          have hxC : x ∈ C := by
            apply hsub
            rw [List.mem_toFinset, heq]
            simp [hxPre]
          have : x ∈ C ∩ X := Finset.mem_inter.mpr ⟨hxC, hxX⟩
          rw [hCX] at this; exact Finset.notMem_empty x this
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert] at hx
      rcases hx with ⟨⟨hxC, hxnotPrefix⟩, (hxu | hxX)⟩
      · have hxpref : x ∈ (pre ++ [u]).toFinset := by
          rw [hxu]; simp
        exact hxnotPrefix hxpref
      · have : x ∈ C ∩ X := Finset.mem_inter.mpr ⟨hxC, hxX⟩
        rw [hCX] at this; exact Finset.notMem_empty x this
  · -- 末支
    refine ⟨?_, ?_, ?_⟩
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hx
      rcases hx with ⟨(hxP | hxT), hxC, hxnotL⟩
      · have : x ∈ P ∩ C := Finset.mem_inter.mpr ⟨hxP, hxC⟩
        rw [hPC] at this; exact Finset.notMem_empty x this
      · rw [List.mem_toFinset] at hxT
        have hxL : x ∈ l.toFinset :=
          List.mem_toFinset.mpr (List.mem_of_mem_take hxT)
        exact hxnotL hxL
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_inter, Finset.mem_union, Finset.mem_union] at hx
      rcases hx with ⟨(hxP | hxT), (hxX | hxD)⟩
      · have : x ∈ P ∩ X := Finset.mem_inter.mpr ⟨hxP, hxX⟩
        rw [hPX] at this; exact Finset.notMem_empty x this
      · rw [List.mem_toFinset] at hxD
        have hxL : x ∈ l.toFinset :=
          List.mem_toFinset.mpr (List.mem_of_mem_drop hxD)
        have hxC : x ∈ C := hsub hxL
        have : x ∈ P ∩ C := Finset.mem_inter.mpr ⟨hxP, hxC⟩
        rw [hPC] at this; exact Finset.notMem_empty x this
      · rw [List.mem_toFinset] at hxT
        have hxL : x ∈ l.toFinset :=
          List.mem_toFinset.mpr (List.mem_of_mem_take hxT)
        have hxC : x ∈ C := hsub hxL
        have : x ∈ C ∩ X := Finset.mem_inter.mpr ⟨hxC, hxX⟩
        rw [hCX] at this; exact Finset.notMem_empty x this
      · rw [List.mem_toFinset] at hxT hxD
        have hl_nd : (l.take s' ++ l.drop s').Nodup := by
          rw [List.take_append_drop]; exact hl
        exact (List.nodup_append.mp hl_nd).2.2 x hxT x hxD rfl
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hx
      rcases hx with ⟨⟨hxC, hxnotL⟩, (hxX | hxD)⟩
      · have : x ∈ C ∩ X := Finset.mem_inter.mpr ⟨hxC, hxX⟩
        rw [hCX] at this; exact Finset.notMem_empty x this
      · rw [List.mem_toFinset] at hxD
        have hxL : x ∈ l.toFinset :=
          List.mem_toFinset.mpr (List.mem_of_mem_drop hxD)
        exact hxnotL hxL

/-- BR2 两支均保持 P、C、X 两两不交不变量。 -/
theorem br2_preserves_StateInv {st : State γ} {up : γ}
    (hinv : StateInv st) (hup : up ∈ st.C) :
    StateInv (br2Exclude st up) ∧ StateInv (br2Include st up) := by
  rcases hinv with ⟨hPC, hPX, hCX⟩
  constructor
  · change StateInv { P := st.P, C := st.C.erase up, X := insert up st.X }
    refine ⟨?_, ?_, ?_⟩
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_inter, Finset.mem_erase] at hx
      rcases hx with ⟨hxP, _, hxC⟩
      have : x ∈ st.P ∩ st.C := Finset.mem_inter.mpr ⟨hxP, hxC⟩
      rw [hPC] at this; exact Finset.notMem_empty x this
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_inter, Finset.mem_insert] at hx
      rcases hx with ⟨hxP, (hxu | hxX)⟩
      · have hxP' : up ∈ st.P := by rw [hxu] at hxP; exact hxP
        have : up ∈ st.P ∩ st.C := Finset.mem_inter.mpr ⟨hxP', hup⟩
        rw [hPC] at this; exact Finset.notMem_empty up this
      · have : x ∈ st.P ∩ st.X := Finset.mem_inter.mpr ⟨hxP, hxX⟩
        rw [hPX] at this; exact Finset.notMem_empty x this
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_inter, Finset.mem_erase, Finset.mem_insert] at hx
      rcases hx with ⟨⟨hxne, hxC⟩, (hxu | hxX)⟩
      · exact hxne hxu
      · have : x ∈ st.C ∩ st.X := Finset.mem_inter.mpr ⟨hxC, hxX⟩
        rw [hCX] at this; exact Finset.notMem_empty x this
  · change StateInv { P := insert up st.P, C := st.C.erase up, X := st.X }
    refine ⟨?_, ?_, ?_⟩
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with ⟨(hxu | hxP), hxne, hxC⟩
      · exact hxne hxu
      · have : x ∈ st.P ∩ st.C := Finset.mem_inter.mpr ⟨hxP, hxC⟩
        rw [hPC] at this; exact Finset.notMem_empty x this
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_inter, Finset.mem_insert] at hx
      rcases hx with ⟨(hxu | hxP), hxX⟩
      · have hxX' : up ∈ st.X := by rw [hxu] at hxX; exact hxX
        have : up ∈ st.C ∩ st.X := Finset.mem_inter.mpr ⟨hup, hxX'⟩
        rw [hCX] at this; exact Finset.notMem_empty up this
      · have : x ∈ st.P ∩ st.X := Finset.mem_inter.mpr ⟨hxP, hxX⟩
        rw [hPX] at this; exact Finset.notMem_empty x this
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [Finset.mem_inter, Finset.mem_erase] at hx
      rcases hx with ⟨⟨_, hxC⟩, hxX⟩
      have : x ∈ st.C ∩ st.X := Finset.mem_inter.mpr ⟨hxC, hxX⟩
      rw [hCX] at this; exact Finset.notMem_empty x this

/-- 任一步 Child 保持 StateInv。 -/
theorem child_preserves_StateInv {s : ℕ} {st st' : State γ}
    (hinv : StateInv st) (h : Child s side adj st st') : StateInv st' := by
  cases h with
  | br1 l hup hl hlC hanti hP hne hbranch =>
      have hsub : l.toFinset ⊆ st.C := by
        rw [hlC]; exact Finset.filter_subset _ _
      exact br1Branch_preserves_StateInv hinv hl hsub hbranch
  | br2 hup hchoice =>
      have hboth := br2_preserves_StateInv (st := st) (up := _) hinv hup
      rcases hchoice with rfl | rfl
      · exact hboth.1
      · exact hboth.2

/-- 分支关系自反传递闭包。 -/
inductive Reachable (s : ℕ) (side : γ → Bool) (adj : γ → γ → Bool) :
    State γ → State γ → Prop
  | refl (st : State γ) : Reachable s side adj st st
  | step {st st' st'' : State γ} :
      Child s side adj st st' → Reachable s side adj st' st'' →
      Reachable s side adj st st''

/-- 可达状态的候选集基数不增。 -/
theorem reachable_C_card_le {s : ℕ} {st st' : State γ}
    (h : Reachable s side adj st st') : st'.C.card ≤ st.C.card := by
  induction h with
  | refl => exact le_rfl
  | step hc _ ih =>
      exact le_trans ih (le_of_lt (child_C_card_lt (side := side) (adj := adj) hc))

/-- 可达状态保持 StateInv。 -/
theorem reachable_preserves_StateInv {s : ℕ} {st st' : State γ}
    (hinv : StateInv st) (h : Reachable s side adj st st') : StateInv st' := by
  induction h with
  | refl => exact hinv
  | step hc _ ih =>
      exact ih (child_preserves_StateInv (side := side) (adj := adj) hinv hc)


/-- 每次分支候选集至少减少 1。 -/
theorem child_C_card_succ_le {s : ℕ} {st st' : State γ}
    (h : Child s side adj st st') : st'.C.card + 1 ≤ st.C.card :=
  Nat.succ_le_of_lt (child_C_card_lt (side := side) (adj := adj) h)

/-- 分解初始状态在 BR1/BR2 条件成立时，存在覆盖目标解的合法子分支。 -/
theorem decomposition_initial_step_covers
    (hsymm : ∀ x y, adj x y = true → adj y x = true)
    (hhet : ∀ x y, adj x y = true → side y ≠ side x)
    (rank : γ → ℕ) (hinj : ∀ x y, rank x = rank y → x = y)
    (s : ℕ) (v : γ) (B : Finset γ)
    (hvB : v ∈ B)
    (hmin : ∀ w ∈ B, rank v ≤ rank w)
    (hB : IsBipU side adj s B)
    (hdiam : ∀ w ∈ B, w = v ∨ Hop12 adj v w ∨ Dist3 adj v w)
    (hbr : (∃ up ∈ (fastInitial adj rank v (B ∩ ThreeHopGt adj rank v)).P,
              (AntiSet side adj (fastInitial adj rank v (B ∩ ThreeHopGt adj rank v)).P up).card ≤ s ∧
              s < (AntiSet side adj ((fastInitial adj rank v (B ∩ ThreeHopGt adj rank v)).P ∪
                (fastInitial adj rank v (B ∩ ThreeHopGt adj rank v)).C) up).card) ∨
           (fastInitial adj rank v (B ∩ ThreeHopGt adj rank v)).C.Nonempty) :
    ∃ st' : State γ,
      Child s side adj (fastInitial adj rank v (B ∩ ThreeHopGt adj rank v)) st' ∧
        Covers B st' := by
  have hinit := decomposition_initial_state side adj hsymm hhet rank hinj s v B
    hvB hmin hB hdiam
  obtain ⟨hcov, hinv⟩ := hinit
  exact exists_child_covering (side := side) (adj := adj) hcov hinv hB hbr

end Audit.A4368
