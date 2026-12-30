import Mathlib
import Audit.A2924
import Audit.A2924s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2924s19

open Audit.A2924 Audit.A2924s19 Finset SimpleGraph

private theorem adj19 {n : ℕ} (x y : Fin n) :
    (modifiedBipartiteGraph n).Adj (.inl x) (.inr y) ↔ (x,y) ∈ grDeleted n := by
  simp only [modifiedBipartiteGraph, fromRel_adj, modifiedBipartiteRel, grDeleted,
    mem_filter, mem_univ, true_and, or_false]
  simp only [ne_eq, Sum.inl_ne_inr, not_false_eq_true, true_and, Fin.ext_iff]
  exact and_congr (not_congr eq_comm) (not_congr eq_comm)

private theorem samePartL19 {n : ℕ} (i j : Fin n) :
    ¬ (modifiedBipartiteGraph n).Adj (.inl i) (.inl j) := by
  simp [modifiedBipartiteGraph, fromRel_adj, modifiedBipartiteRel]

private theorem samePartR19 {n : ℕ} (i j : Fin n) :
    ¬ (modifiedBipartiteGraph n).Adj (.inr i) (.inr j) := by
  simp [modifiedBipartiteGraph, fromRel_adj, modifiedBipartiteRel]

private theorem degreeL19 {n : ℕ} (x : Fin n) :
    ((grDeleted n).filter fun e => e.1 = x).card =
      ({w | (modifiedBipartiteGraph n).Adj (.inl x) w}).ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun a _ => Sum.inr a.2) ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    change i = x at h₂
    subst x
    exact (adj19 i j).mpr h₁
  · intro a b ha hb he
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) (Sum.inr.inj he)
  · rintro (i|j) h
    · exact (samePartL19 x i h).elim
    · exact ⟨(x,j),mem_filter.mpr ⟨(adj19 x j).mp h,rfl⟩,rfl⟩

private theorem degreeR19 {n : ℕ} (y : Fin n) :
    ((grDeleted n).filter fun e => e.2 = y).card =
      ({w | (modifiedBipartiteGraph n).Adj (.inr y) w}).ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun a _ => Sum.inl a.1) ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    change j = y at h₂
    subst y
    exact ((adj19 i j).mpr h₁).symm
  · intro a b ha hb he
    exact Prod.ext (Sum.inl.inj he) ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  · rintro (i|j) h
    · exact ⟨(i,y),mem_filter.mpr ⟨(adj19 i y).mp (SimpleGraph.Adj.symm h),rfl⟩,rfl⟩
    · exact (samePartR19 y j h).elim

private abbrev E19 (n : ℕ) := ↥(modifiedBipartiteGraph n).edgeSet

private theorem oriented19 {n : ℕ} (e : E19 n) :
    ∃ p : Fin n × Fin n, p ∈ grDeleted n ∧
      e.val = s(Sum.inl p.1, Sum.inr p.2) := by
  rcases e with ⟨a,ha⟩
  change ∃ p : Fin n × Fin n, p ∈ grDeleted n ∧ a = s(Sum.inl p.1, Sum.inr p.2)
  induction a using Sym2.inductionOn with
  | _ x y =>
    have he := ((modifiedBipartiteGraph n).mem_edgeSet).mp ha
    cases x with
    | inl i =>
      cases y with
      | inl j => exact (samePartL19 i j he).elim
      | inr j => exact ⟨(i,j),(adj19 i j).mp he,rfl⟩
    | inr j =>
      cases y with
      | inl i => exact ⟨(i,j),(adj19 i j).mp he.symm,Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)⟩
      | inr i => exact (samePartR19 j i he).elim

private noncomputable def edgePair19 (n : ℕ) : E19 n ↪ Fin n × Fin n where
  toFun e := Classical.choose (oriented19 e)
  inj' := by
    intro a b h
    change Classical.choose (oriented19 a) = Classical.choose (oriented19 b) at h
    exact Subtype.ext (((Classical.choose_spec (oriented19 a)).2.trans (by
      rw [h]
      exact (Classical.choose_spec (oriented19 b)).2.symm)))

private theorem edgeSpec19 {n : ℕ} (e : E19 n) :
    edgePair19 n e ∈ grDeleted n ∧
      e.val = s(Sum.inl (edgePair19 n e).1, Sum.inr (edgePair19 n e).2) :=
  Classical.choose_spec (oriented19 e)

private theorem onto19 {n : ℕ} (p : Fin n × Fin n) (hp : p ∈ grDeleted n) :
    ∃ e : E19 n, edgePair19 n e = p := by
  let e : E19 n := ⟨s(Sum.inl p.1,Sum.inr p.2),
    (modifiedBipartiteGraph n).mem_edgeSet.mpr ((adj19 p.1 p.2).mpr hp)⟩
  refine ⟨e,?_⟩
  have h : s(Sum.inl (edgePair19 n e).1, Sum.inr (edgePair19 n e).2) =
      s(Sum.inl p.1,Sum.inr p.2) := (edgeSpec19 e).2.symm
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
  · exact Prod.ext (Sum.inl.inj h₁) (Sum.inr.inj h₂)
  · cases h₁

private theorem subset19 {n : ℕ} (M : Finset (E19 n)) :
    M.map (edgePair19 n) ⊆ grDeleted n := by
  intro p hp
  obtain ⟨e,_,rfl⟩ := mem_map.mp hp
  exact (edgeSpec19 e).1

private theorem lift19 {n : ℕ} (M : Finset (Fin n × Fin n)) (h : M ⊆ grDeleted n) :
    ∃ N : Finset (E19 n), N.map (edgePair19 n) = M := by
  classical
  let _ : Fintype (E19 n) := Fintype.ofFinite _
  refine ⟨univ.filter (fun e => edgePair19 n e ∈ M), ?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨e,he,rfl⟩ := mem_map.mp hp
    exact (mem_filter.mp he).2
  · intro hp
    obtain ⟨e,rfl⟩ := onto19 p (h hp)
    exact mem_map.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩

private theorem colorCount19 {n : ℕ} (c : Fin n × Fin n → Fin (n-2))
    (b : E19 n → Fin (n-2)) (h : ∀ e, b e = c (edgePair19 n e)) (a : Fin (n-2)) :
    ((grDeleted n).filter (fun p => c p = a)).card = ({e | b e = a}).ncard := by
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun e _ => edgePair19 n e) ?_ ?_ ?_
  · intro e he
    exact mem_filter.mpr ⟨(edgeSpec19 e).1,(h e).symm.trans he⟩
  · exact fun _ _ _ _ hxy => (edgePair19 n).injective hxy
  · intro p hp
    obtain ⟨hp',hc⟩ := mem_filter.mp hp
    obtain ⟨e,rfl⟩ := onto19 p hp'
    exact ⟨e,(h e).trans hc,rfl⟩

private theorem disjoint19 {n : ℕ} (a b : E19 n) :
    (∀ v, v ∈ a.val → v ∉ b.val) ↔
    (edgePair19 n a).1 ≠ (edgePair19 n b).1 ∧
      (edgePair19 n a).2 ≠ (edgePair19 n b).2 := by
  rw [(edgeSpec19 a).2,(edgeSpec19 b).2]
  simp only [Sym2.mem_iff]
  constructor
  · intro h
    exact ⟨fun x => h _ (.inl rfl) (.inl (congrArg Sum.inl x)),
      fun x => h _ (.inr rfl) (.inr (congrArg Sum.inr x))⟩
  · rintro ⟨h₁,h₂⟩ v (rfl|rfl) (e|e)
    · exact h₁ (Sum.inl.inj e)
    · cases e
    · cases e
    · exact h₂ (Sum.inr.inj e)

private theorem match19 {n : ℕ} (c : Fin n × Fin n → Fin (n-2))
    (b : E19 n → Fin (n-2)) (h : ∀ e, b e = c (edgePair19 n e))
    (M : Finset (E19 n)) :
    grMatch c (M.map (edgePair19 n)) ↔
      isMatching (modifiedBipartiteGraph n) M ∧
      isRainbow (modifiedBipartiteGraph n) b M := by
  constructor
  · intro H
    have hp (x : E19 n) (hx : x ∈ M) : edgePair19 n x ∈ M.map (edgePair19 n) :=
      mem_map.mpr ⟨x,hx,rfl⟩
    constructor
    · intro x hx y hy he
      have w := H _ (hp x hx) _ (hp y hy) ((edgePair19 n).injective.ne he)
      exact (disjoint19 x y).mpr ⟨w.1,w.2.1⟩
    · intro x hx y hy he
      rw [h,h]
      exact (H _ (hp x hx) _ (hp y hy) ((edgePair19 n).injective.ne he)).2.2
  · rintro ⟨hm,hr⟩ p hp q hq hne
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hq
    have hxy : x ≠ y := fun hxy => hne (congrArg (edgePair19 n) hxy)
    have z := (disjoint19 x y).mp (hm x hx y hy hxy)
    exact ⟨z.1,z.2,by rw [← h,← h]; exact hr x hx y hy hxy⟩

private theorem extend19 {n : ℕ} (hn : 2 < n) (b : E19 n → Fin (n-2)) :
    ∃ c : Fin n × Fin n → Fin (n-2), ∀ e, b e = c (edgePair19 n e) := by
  classical
  let pick (p : Fin n × Fin n) (hp : p ∈ grDeleted n) := Classical.choose (onto19 p hp)
  refine ⟨fun p => if h : p ∈ grDeleted n then b (pick p h) else ⟨0, by omega⟩, ?_⟩
  intro e
  dsimp only
  rw [dite_eq_left (edgeSpec19 e).1]
  apply congrArg b
  apply (edgePair19 n).injective
  exact (Classical.choose_spec (onto19 _ (edgeSpec19 e).1)).symm

theorem solution : Audit.A2924.claim_19 ↔ Audit.A2924s19.claim_1 := by
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨_,hl,hr,c,hc,hm⟩ := h n hn
    let b : E19 n → Fin (n-2) := fun e => c (edgePair19 n e)
    refine ⟨?_,b,?_,?_⟩
    · rintro (x|y)
      · exact (degreeL19 x).symm.trans (hl x)
      · exact (degreeR19 y).symm.trans (hr y)
    · intro a
      exact (colorCount19 c b (fun _ => rfl) a).symm.trans (hc a)
    · rintro ⟨M,hM,hR,hsize⟩
      have bound := hm _ (subset19 M) ((match19 c b (fun _ => rfl) M).mpr ⟨hM,hR⟩)
      rw [card_map] at bound
      linarith
  · rintro ⟨N,h⟩
    refine ⟨max N 3,?_⟩
    intro n hn
    have h₃ : 2 < n := by omega
    obtain ⟨hd,b,hb,hm⟩ := h n (le_trans (le_max_left _ _) hn)
    obtain ⟨c,hc⟩ := extend19 h₃ b
    refine ⟨h₃,fun x => (degreeL19 x).trans (hd _),
      fun y => (degreeR19 y).trans (hd _),c,fun a => (colorCount19 c b hc a).trans (hb a),?_⟩
    intro R hR hM
    obtain ⟨M,rfl⟩ := lift19 _ hR
    obtain ⟨h₁,h₂⟩ := (match19 c b hc M).mp hM
    rw [card_map]
    by_contra! hsize
    exact hm ⟨M,h₁,h₂,by linarith⟩

end Sub.S2924s19
