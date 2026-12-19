import Mathlib
import Audit.A7268

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8079

-- arXiv:2103.05995v2, Theorems 3.4, 3.7 and 3.10 as displayed.
-- Each statement chooses individual representatives and excludes a
-- finite set of these graphs. In each example below two NONISOMORPHIC
-- members of one class may exchange roles, contradicting strict order.
-- This concerns the literal representative exclusion. It does not refute
-- a comparison excluding every member of the indicated classes.
open Audit.A7268

open SimpleGraph Finset

variable {n : ℕ} [NeZero n]

private abbrev Links (n : ℕ) := List (Fin n × Fin n)

private def pairs (L : Links n) : Finset (Sym2 (Fin n)) :=
  (L.map (fun e => s(e.1,e.2))).toFinset

private def makeGraph (L : Links n) : SimpleGraph (Fin n) :=
  fromEdgeSet (pairs L : Set (Sym2 (Fin n)))

private def rawDegree (L : Links n) (x : Fin n) := ((pairs L).filter (fun e => x ∈ e)).card

private def rawCount (D : Fin n → ℕ) (i : ℕ) := (univ.filter (fun v => D v = i)).card

private def rawMult (L : Links n) (D : Fin n → ℕ) (i j : ℕ) :=
  ((pairs L).filter (fun e => Sym2.lift ⟨fun a b =>
    if ({D a,D b} : Finset ℕ) = {i,j} then 1 else 0, by
      intro a b
      simp only
      rw [Finset.pair_comm]⟩ e = (1:ℕ))).card

private abbrev Checked (L : Links n) (D : Fin n → ℕ) :=
  (∀ a ∈ L, a.1 ≠ a.2) ∧
  (∀ x : Fin n, 0 < x.val → ∃ y : Fin n, y.val < x.val ∧ s(x,y) ∈ pairs L) ∧
  (∀ x : Fin n, rawDegree L x = D x)

variable {L : Links n} {D : Fin n → ℕ}

omit [NeZero n] in
private lemma edge_table (h : Checked L D) :
    (by let := Classical.decRel (makeGraph L).Adj
        exact (makeGraph L).edgeFinset) = pairs L := by
  let := Classical.decRel (makeGraph L).Adj
  change (makeGraph L).edgeFinset = _
  ext e
  rw [mem_edgeFinset, makeGraph, edgeSet_fromEdgeSet]
  refine ⟨fun he => he.1, fun he => ⟨he, ?_⟩⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  exact h.1 a ha

private lemma table_connected (h : Checked L D) : (makeGraph L).Connected := by
  have hr (x : Fin n) : (makeGraph L).Reachable x 0 := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      rcases eq_or_ne x 0 with rfl|hx
      · exact Reachable.refl _
      obtain ⟨y,hy,he⟩ := h.2.1 x (Nat.pos_of_ne_zero fun ht => hx (Fin.ext ht))
      have ha : (makeGraph L).Adj x y :=
        (fromEdgeSet_adj _).mpr ⟨he, (show y < x from hy).ne'⟩
      exact ha.reachable.trans (ih y hy)
  exact Connected.mk fun i j => (hr i).trans (hr j).symm

omit [NeZero n] in
private lemma table_edges (h : Checked L D) : somborEdgeNum (makeGraph L) = (pairs L).card :=
  congrArg Finset.card (edge_table h)

omit [NeZero n] in
private lemma table_degree (h : Checked L D) (x : Fin n) :
    somborDeg (makeGraph L) x = D x := by
  let := Classical.decRel (makeGraph L).Adj
  change (makeGraph L).degree x = _
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, edge_table h]
  exact h.2.2 x

omit [NeZero n] in
private lemma table_counts (h : Checked L D) (i : ℕ) :
    somborVertCount (makeGraph L) i = rawCount D i := by
  simp [somborVertCount, table_degree h, rawCount]

omit [NeZero n] in
private lemma table_mult (h : Checked L D) (i j : ℕ) :
    somborEdgeMult (makeGraph L) i j = rawMult L D i j := by
  let := Classical.decRel (makeGraph L).Adj
  have hd (x : Fin n) : (makeGraph L).degree x = D x := table_degree h x
  unfold somborEdgeMult
  simp_rw [edge_table h,hd]
  rfl

omit [NeZero n] in
private lemma table_chem (h : Checked L D) (hd : ∀ i, D i ≤ 4) :
    somborChem (makeGraph L) := by
  intro x
  rw [table_degree h x]
  exact hd x

private lemma table_tree (h : Checked L D) (he : (pairs L).card + 1 = n)
    (hd : ∀ i, D i ≤ 4) : somborCT (makeGraph L) := by
  let := Classical.decRel (makeGraph L).Adj
  refine ⟨isTree_iff_connected_and_card.mpr ⟨table_connected h, ?_⟩, table_chem h hd⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card,
    edge_table h, Fintype.card_fin]
  exact he

omit [NeZero n] in
private lemma pair_adj (h : Checked L D) (x y : Fin n) :
    (makeGraph L).Adj x y ↔ s(x,y) ∈ pairs L := by
  let := Classical.decRel (makeGraph L).Adj
  rw [← edge_table h, mem_edgeFinset, mem_edgeSet]

omit [NeZero n] in
private lemma different {K : Links n} {R : Fin n → ℕ} (h : Checked L D) (g : Checked K R)
    (hne : pairs L ≠ pairs K) : makeGraph L ≠ makeGraph K := by
  intro he
  apply hne
  ext e
  refine Sym2.inductionOn e fun x y => ?_
  rw [← pair_adj h, ← pair_adj g, he]

private abbrev twoSteps (L : Links n) (D : Fin n → ℕ) (a b : ℕ) : Prop :=
  ∃ x y : Fin n, x ≠ y ∧ D x = a ∧ D y = b ∧ ∃ z, s(x,z) ∈ pairs L ∧ s(z,y) ∈ pairs L

omit [NeZero n] in
private lemma not_iso {K : Links n} {R : Fin n → ℕ} (h : Checked L D) (g : Checked K R)
    (a b : ℕ) (h₁ : twoSteps L D a b) (h₂ : ¬ twoSteps K R a b) :
    ¬ Nonempty (makeGraph L ≃g makeGraph K) := by
  let := Classical.decRel (makeGraph L).Adj
  let := Classical.decRel (makeGraph K).Adj
  rintro ⟨f⟩
  obtain ⟨x,y,hxy,hx,hy,z,hz,hz'⟩ := h₁
  have hd (i) : R (f i) = D i := by
    rw [← table_degree g, ← table_degree h]
    exact f.degree_eq _
  exact h₂ ⟨f x,f y,f.injective.ne hxy,(hd x).trans hx,(hd y).trans hy,f z,
    (pair_adj g _ _).mp (f.map_adj_iff.mpr ((pair_adj h _ _).mpr hz)),
    (pair_adj g _ _).mp (f.map_adj_iff.mpr ((pair_adj h _ _).mpr hz'))⟩

omit [NeZero n] in
private lemma noniso_ne {K : Links n} (h : ¬ Nonempty (makeGraph L ≃g makeGraph K)) :
    makeGraph L ≠ makeGraph K := by
  intro he
  exact h (by rw [he]; exact ⟨Iso.refl⟩)

private def alpha1 : Links 7 :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0)]
private def deg_alpha1 : Fin 7 → ℕ := ![2,2,2,2,2,2,2]
private lemma ok_alpha1 : Checked alpha1 deg_alpha1 := by decide +kernel
private lemma has_alpha1 : somborAlpha1 (makeGraph alpha1) := by
  refine ⟨⟨table_connected ok_alpha1, table_chem ok_alpha1 (by decide +kernel), ?_⟩,?_⟩
  · rw [table_edges ok_alpha1,Fintype.card_fin]
    decide +kernel
  unfold somborH1
  simp only [table_counts ok_alpha1, table_mult ok_alpha1, Fintype.card_fin]
  decide +kernel

private def alpha2 : Links 7 :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6)]
private def deg_alpha2 : Fin 7 → ℕ := ![3,2,2,2,2,2,1]
private lemma ok_alpha2 : Checked alpha2 deg_alpha2 := by decide +kernel
private lemma has_alpha2 : somborAlpha2 (makeGraph alpha2) := by
  refine ⟨⟨table_connected ok_alpha2, table_chem ok_alpha2 (by decide +kernel), ?_⟩,?_⟩
  · rw [table_edges ok_alpha2,Fintype.card_fin]
    decide +kernel
  unfold somborH2
  simp only [table_counts ok_alpha2, table_mult ok_alpha2, Fintype.card_fin]
  decide +kernel

private def alpha3 : Links 7 :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(5,6)]
private def deg_alpha3 : Fin 7 → ℕ := ![3,2,2,2,2,2,1]
private lemma ok_alpha3 : Checked alpha3 deg_alpha3 := by decide +kernel
private lemma has_alpha3 : somborAlpha3 (makeGraph alpha3) := by
  refine ⟨⟨table_connected ok_alpha3, table_chem ok_alpha3 (by decide +kernel), ?_⟩,?_⟩
  · rw [table_edges ok_alpha3,Fintype.card_fin]
    decide +kernel
  unfold somborH2
  simp only [table_counts ok_alpha3, table_mult ok_alpha3, Fintype.card_fin]
  decide +kernel

private def alpha3b : Links 7 :=
  [(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(5,6)]
private def deg_alpha3b : Fin 7 → ℕ := ![3,2,2,2,2,2,1]
private lemma ok_alpha3b : Checked alpha3b deg_alpha3b := by decide +kernel
private lemma has_alpha3b : somborAlpha3 (makeGraph alpha3b) := by
  refine ⟨⟨table_connected ok_alpha3b, table_chem ok_alpha3b (by decide +kernel), ?_⟩,?_⟩
  · rw [table_edges ok_alpha3b,Fintype.card_fin]
    decide +kernel
  unfold somborH2
  simp only [table_counts ok_alpha3b, table_mult ok_alpha3b, Fintype.card_fin]
  decide +kernel

private def alpha9 : Links 7 :=
  [(0,1),(1,2),(2,0),(0,3),(3,4),(1,5),(5,6)]
private def deg_alpha9 : Fin 7 → ℕ := ![3,3,2,2,1,2,1]
private lemma ok_alpha9 : Checked alpha9 deg_alpha9 := by decide +kernel
private lemma has_alpha9 : somborAlpha9 (makeGraph alpha9) := by
  refine ⟨⟨table_connected ok_alpha9, table_chem ok_alpha9 (by decide +kernel), ?_⟩,?_⟩
  · rw [table_edges ok_alpha9,Fintype.card_fin]
    decide +kernel
  unfold somborH4
  simp only [table_counts ok_alpha9, table_mult ok_alpha9, Fintype.card_fin]
  decide +kernel

private def beta2 : Links 6 :=
  [(0,1),(0,2),(2,1),(0,3),(3,4),(4,5),(5,1)]
private def deg_beta2 : Fin 6 → ℕ := ![3,3,2,2,2,2]
private lemma ok_beta2 : Checked beta2 deg_beta2 := by decide +kernel
private lemma has_beta2 : somborBeta2 (makeGraph beta2) := by
  refine ⟨⟨table_connected ok_beta2, table_chem ok_beta2 (by decide +kernel), ?_⟩,?_⟩
  · rw [table_edges ok_beta2,Fintype.card_fin]
    decide +kernel
  unfold somborB2
  simp only [table_counts ok_beta2, table_mult ok_beta2, Fintype.card_fin]
  decide +kernel

private def beta2b : Links 6 :=
  [(0,1),(0,2),(2,3),(3,1),(0,4),(4,5),(5,1)]
private def deg_beta2b : Fin 6 → ℕ := ![3,3,2,2,2,2]
private lemma ok_beta2b : Checked beta2b deg_beta2b := by decide +kernel
private lemma has_beta2b : somborBeta2 (makeGraph beta2b) := by
  refine ⟨⟨table_connected ok_beta2b, table_chem ok_beta2b (by decide +kernel), ?_⟩,?_⟩
  · rw [table_edges ok_beta2b,Fintype.card_fin]
    decide +kernel
  unfold somborB2
  simp only [table_counts ok_beta2b, table_mult ok_beta2b, Fintype.card_fin]
  decide +kernel

private def beta3 : Links 6 :=
  [(0,1),(1,2),(0,3),(2,3),(0,4),(4,5),(2,5)]
private def deg_beta3 : Fin 6 → ℕ := ![3,2,3,2,2,2]
private lemma ok_beta3 : Checked beta3 deg_beta3 := by decide +kernel
private lemma has_beta3 : somborBeta3 (makeGraph beta3) := by
  refine ⟨⟨table_connected ok_beta3, table_chem ok_beta3 (by decide +kernel), ?_⟩,?_⟩
  · rw [table_edges ok_beta3,Fintype.card_fin]
    decide +kernel
  unfold somborB2
  simp only [table_counts ok_beta3, table_mult ok_beta3, Fintype.card_fin]
  decide +kernel

private def beta9 : Links 6 :=
  [(0,1),(1,2),(2,0),(0,3),(1,3),(2,4),(4,5)]
private def deg_beta9 : Fin 6 → ℕ := ![3,3,3,2,2,1]
private lemma ok_beta9 : Checked beta9 deg_beta9 := by decide +kernel
private lemma has_beta9 : somborBeta9 (makeGraph beta9) := by
  refine ⟨⟨table_connected ok_beta9, table_chem ok_beta9 (by decide +kernel), ?_⟩,?_⟩
  · rw [table_edges ok_beta9,Fintype.card_fin]
    decide +kernel
  unfold somborB4
  simp only [table_counts ok_beta9, table_mult ok_beta9, Fintype.card_fin]
  decide +kernel

private def a1 : Links 13 :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,12)]
private def deg_a1 : Fin 13 → ℕ := ![1,2,2,2,2,2,2,2,2,2,2,2,1]
private lemma ok_a1 : Checked a1 deg_a1 := by decide +kernel
private lemma has_a1 : somborA1 (makeGraph a1) := by
  unfold somborA1 somborAClass
  refine ⟨table_tree ok_a1 (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · apply Finset.sup_le
    intro i _
    rw [table_degree ok_a1]
    exact (show ∀ j, deg_a1 j ≤ 3 by decide +kernel) i
  simp only [table_counts ok_a1, table_mult ok_a1, Fintype.card_fin]
  decide +kernel

private def a2 : Links 13 :=
  [(0,1),(0,2),(0,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,12)]
private def deg_a2 : Fin 13 → ℕ := ![3,1,1,2,2,2,2,2,2,2,2,2,1]
private lemma ok_a2 : Checked a2 deg_a2 := by decide +kernel
private lemma has_a2 : somborA2 (makeGraph a2) := by
  unfold somborA2 somborAClass
  refine ⟨table_tree ok_a2 (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · apply Finset.sup_le
    intro i _
    rw [table_degree ok_a2]
    exact (show ∀ j, deg_a2 j ≤ 3 by decide +kernel) i
  simp only [table_counts ok_a2, table_mult ok_a2, Fintype.card_fin]
  decide +kernel

private def a3 : Links 13 :=
  [(0,1),(0,2),(2,3),(0,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,12)]
private def deg_a3 : Fin 13 → ℕ := ![3,1,2,1,2,2,2,2,2,2,2,2,1]
private lemma ok_a3 : Checked a3 deg_a3 := by decide +kernel
private lemma has_a3 : somborA3 (makeGraph a3) := by
  unfold somborA3 somborAClass
  refine ⟨table_tree ok_a3 (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · apply Finset.sup_le
    intro i _
    rw [table_degree ok_a3]
    exact (show ∀ j, deg_a3 j ≤ 3 by decide +kernel) i
  simp only [table_counts ok_a3, table_mult ok_a3, Fintype.card_fin]
  decide +kernel

private def a4 : Links 13 :=
  [(0,1),(1,2),(0,3),(3,4),(0,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,12)]
private def deg_a4 : Fin 13 → ℕ := ![3,2,1,2,1,2,2,2,2,2,2,2,1]
private lemma ok_a4 : Checked a4 deg_a4 := by decide +kernel
private lemma has_a4 : somborA4 (makeGraph a4) := by
  unfold somborA4 somborAClass
  refine ⟨table_tree ok_a4 (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · apply Finset.sup_le
    intro i _
    rw [table_degree ok_a4]
    exact (show ∀ j, deg_a4 j ≤ 3 by decide +kernel) i
  simp only [table_counts ok_a4, table_mult ok_a4, Fintype.card_fin]
  decide +kernel

private def a4b : Links 13 :=
  [(0,1),(1,2),(2,3),(3,4),(0,5),(5,6),(6,7),(7,8),(0,9),(9,10),(10,11),(11,12)]
private def deg_a4b : Fin 13 → ℕ := ![3,2,2,2,1,2,2,2,1,2,2,2,1]
private lemma ok_a4b : Checked a4b deg_a4b := by decide +kernel
private lemma has_a4b : somborA4 (makeGraph a4b) := by
  unfold somborA4 somborAClass
  refine ⟨table_tree ok_a4b (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · apply Finset.sup_le
    intro i _
    rw [table_degree ok_a4b]
    exact (show ∀ j, deg_a4b j ≤ 3 by decide +kernel) i
  simp only [table_counts ok_a4b, table_mult ok_a4b, Fintype.card_fin]
  decide +kernel

private def a5 : Links 13 :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(0,9),(0,10),(8,11),(8,12)]
private def deg_a5 : Fin 13 → ℕ := ![3,2,2,2,2,2,2,2,3,1,1,1,1]
private lemma ok_a5 : Checked a5 deg_a5 := by decide +kernel
private lemma has_a5 : somborA5 (makeGraph a5) := by
  unfold somborA5 somborAClass
  refine ⟨table_tree ok_a5 (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · apply Finset.sup_le
    intro i _
    rw [table_degree ok_a5]
    exact (show ∀ j, deg_a5 j ≤ 3 by decide +kernel) i
  simp only [table_counts ok_a5, table_mult ok_a5, Fintype.card_fin]
  decide +kernel

private def a6 : Links 13 :=
  [(0,1),(1,2),(0,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(0,10),(2,11),(2,12)]
private def deg_a6 : Fin 13 → ℕ := ![3,2,3,2,2,2,2,2,2,1,1,1,1]
private lemma ok_a6 : Checked a6 deg_a6 := by decide +kernel
private lemma has_a6 : somborA6 (makeGraph a6) := by
  unfold somborA6 somborAClass
  refine ⟨table_tree ok_a6 (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · apply Finset.sup_le
    intro i _
    rw [table_degree ok_a6]
    exact (show ∀ j, deg_a6 j ≤ 3 by decide +kernel) i
  simp only [table_counts ok_a6, table_mult ok_a6, Fintype.card_fin]
  decide +kernel

private def a7 : Links 13 :=
  [(0,1),(1,2),(0,3),(3,4),(4,5),(5,6),(6,7),(7,8),(0,9),(9,10),(2,11),(2,12)]
private def deg_a7 : Fin 13 → ℕ := ![3,2,3,2,2,2,2,2,1,2,1,1,1]
private lemma ok_a7 : Checked a7 deg_a7 := by decide +kernel
private lemma has_a7 : somborA7 (makeGraph a7) := by
  unfold somborA7 somborAClass
  refine ⟨table_tree ok_a7 (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · apply Finset.sup_le
    intro i _
    rw [table_degree ok_a7]
    exact (show ∀ j, deg_a7 j ≤ 3 by decide +kernel) i
  simp only [table_counts ok_a7, table_mult ok_a7, Fintype.card_fin]
  decide +kernel

private def a8 : Links 13 :=
  [(0,1),(0,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,9),(0,10),(1,11),(1,12)]
private def deg_a8 : Fin 13 → ℕ := ![3,3,2,2,2,2,2,2,2,1,1,1,1]
private lemma ok_a8 : Checked a8 deg_a8 := by decide +kernel
private lemma has_a8 : somborA8 (makeGraph a8) := by
  unfold somborA8 somborAClass
  refine ⟨table_tree ok_a8 (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · apply Finset.sup_le
    intro i _
    rw [table_degree ok_a8]
    exact (show ∀ j, deg_a8 j ≤ 3 by decide +kernel) i
  simp only [table_counts ok_a8, table_mult ok_a8, Fintype.card_fin]
  decide +kernel

private def a9 : Links 13 :=
  [(0,1),(1,2),(0,3),(3,4),(4,5),(5,6),(6,7),(0,8),(8,9),(2,10),(10,11),(2,12)]
private def deg_a9 : Fin 13 → ℕ := ![3,2,3,2,2,2,2,1,2,1,2,1,1]
private lemma ok_a9 : Checked a9 deg_a9 := by decide +kernel
private lemma has_a9 : somborA9 (makeGraph a9) := by
  unfold somborA9 somborAClass
  refine ⟨table_tree ok_a9 (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · apply Finset.sup_le
    intro i _
    rw [table_degree ok_a9]
    exact (show ∀ j, deg_a9 j ≤ 3 by decide +kernel) i
  simp only [table_counts ok_a9, table_mult ok_a9, Fintype.card_fin]
  decide +kernel

private def a10 : Links 13 :=
  [(0,1),(0,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(0,9),(9,10),(1,11),(1,12)]
private def deg_a10 : Fin 13 → ℕ := ![3,3,2,2,2,2,2,2,1,2,1,1,1]
private lemma ok_a10 : Checked a10 deg_a10 := by decide +kernel
private lemma has_a10 : somborA10 (makeGraph a10) := by
  unfold somborA10 somborAClass
  refine ⟨table_tree ok_a10 (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · apply Finset.sup_le
    intro i _
    rw [table_degree ok_a10]
    exact (show ∀ j, deg_a10 j ≤ 3 by decide +kernel) i
  simp only [table_counts ok_a10, table_mult ok_a10, Fintype.card_fin]
  decide +kernel

private def a11 : Links 13 :=
  [(0,1),(1,2),(0,3),(3,4),(4,5),(5,6),(0,7),(7,8),(2,9),(9,10),(2,11),(11,12)]
private def deg_a11 : Fin 13 → ℕ := ![3,2,3,2,2,2,1,2,1,2,1,2,1]
private lemma ok_a11 : Checked a11 deg_a11 := by decide +kernel
private lemma has_a11 : somborA11 (makeGraph a11) := by
  unfold somborA11 somborAClass
  refine ⟨table_tree ok_a11 (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · apply Finset.sup_le
    intro i _
    rw [table_degree ok_a11]
    exact (show ∀ j, deg_a11 j ≤ 3 by decide +kernel) i
  simp only [table_counts ok_a11, table_mult ok_a11, Fintype.card_fin]
  decide +kernel

private def a12 : Links 13 :=
  [(0,1),(0,2),(2,3),(3,4),(4,5),(5,6),(6,7),(0,8),(8,9),(1,10),(10,11),(1,12)]
private def deg_a12 : Fin 13 → ℕ := ![3,3,2,2,2,2,2,1,2,1,2,1,1]
private lemma ok_a12 : Checked a12 deg_a12 := by decide +kernel
private lemma has_a12 : somborA12 (makeGraph a12) := by
  unfold somborA12 somborAClass
  refine ⟨table_tree ok_a12 (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · apply Finset.sup_le
    intro i _
    rw [table_degree ok_a12]
    exact (show ∀ j, deg_a12 j ≤ 3 by decide +kernel) i
  simp only [table_counts ok_a12, table_mult ok_a12, Fintype.card_fin]
  decide +kernel

private def a13 : Links 13 :=
  [(0,1),(0,2),(2,3),(3,4),(4,5),(5,6),(0,7),(7,8),(1,9),(9,10),(1,11),(11,12)]
private def deg_a13 : Fin 13 → ℕ := ![3,3,2,2,2,2,1,2,1,2,1,2,1]
private lemma ok_a13 : Checked a13 deg_a13 := by decide +kernel
private lemma has_a13 : somborA13 (makeGraph a13) := by
  unfold somborA13 somborAClass
  refine ⟨table_tree ok_a13 (by decide +kernel) (by decide +kernel), ?_, ?_⟩
  · apply Finset.sup_le
    intro i _
    rw [table_degree ok_a13]
    exact (show ∀ j, deg_a13 j ≤ 3 by decide +kernel) i
  simp only [table_counts ok_a13, table_mult ok_a13, Fintype.card_fin]
  decide +kernel

private def om : Links 13 :=
  [(0,1),(1,2),(0,3),(3,4),(0,5),(5,6),(1,7),(7,8),(2,9),(9,10),(2,11),(11,12)]
private def deg_om : Fin 13 → ℕ := ![3,3,3,2,1,2,1,2,1,2,1,2,1]
private lemma ok_om : Checked om deg_om := by decide +kernel
private lemma has_om : somborOmega (makeGraph om) := by
  refine ⟨table_tree ok_om (by decide +kernel) (by decide +kernel), ?_⟩
  simp only [table_counts ok_om, table_mult ok_om, Fintype.card_fin]
  decide +kernel

-- An alpha3 graph can have a 5-cycle and a 2-edge tail, or a 4-cycle and a 3-edge tail.
theorem refute_claim_9 : ¬ Audit.A7268.claim_9 := by
  intro h
  have dis : ¬ Nonempty (makeGraph alpha3 ≃g makeGraph alpha3b) :=
    not_iso ok_alpha3 ok_alpha3b 1 3 (by decide +kernel) (by decide +kernel)
  have ex1 : makeGraph alpha3b ∉ ({makeGraph alpha1, makeGraph alpha3, makeGraph alpha2, makeGraph alpha9} : Set (SimpleGraph (Fin 7))) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
    exact ⟨different ok_alpha3b ok_alpha1 (by decide +kernel),
      (noniso_ne dis).symm,
      different ok_alpha3b ok_alpha2 (by decide +kernel),
      different ok_alpha3b ok_alpha9 (by decide +kernel)⟩
  obtain ⟨_, h11, h12, h13⟩ :=
    h (Fin 7) (makeGraph alpha1) (makeGraph alpha3) (makeGraph alpha2) (makeGraph alpha9) (makeGraph alpha3b) (by simp)
      has_alpha1 has_alpha3 has_alpha2 has_alpha9 has_alpha3b.1 ex1
  have h1 := (lt_trans h11 (lt_trans h12 h13))
  have ex2 : makeGraph alpha3 ∉ ({makeGraph alpha1, makeGraph alpha3b, makeGraph alpha2, makeGraph alpha9} : Set (SimpleGraph (Fin 7))) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
    exact ⟨different ok_alpha3 ok_alpha1 (by decide +kernel),
      noniso_ne dis,
      different ok_alpha3 ok_alpha2 (by decide +kernel),
      different ok_alpha3 ok_alpha9 (by decide +kernel)⟩
  obtain ⟨_, h21, h22, h23⟩ :=
    h (Fin 7) (makeGraph alpha1) (makeGraph alpha3b) (makeGraph alpha2) (makeGraph alpha9) (makeGraph alpha3) (by simp)
      has_alpha1 has_alpha3b has_alpha2 has_alpha9 has_alpha3.1 ex2
  have h2 := (lt_trans h21 (lt_trans h22 h23))
  exact lt_asymm h1 h2

-- Two beta2 graphs have three paths between the branch vertices of lengths (1,2,4) and (1,3,3).
theorem refute_claim_11 : ¬ Audit.A7268.claim_11 := by
  intro h
  have dis : ¬ Nonempty (makeGraph beta2 ≃g makeGraph beta2b) :=
    not_iso ok_beta2 ok_beta2b 3 3 (by decide +kernel) (by decide +kernel)
  have ex1 : makeGraph beta2b ∉ ({makeGraph beta2, makeGraph beta3, makeGraph beta9} : Set (SimpleGraph (Fin 6))) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
    exact ⟨(noniso_ne dis).symm,
      different ok_beta2b ok_beta3 (by decide +kernel),
      different ok_beta2b ok_beta9 (by decide +kernel)⟩
  obtain ⟨h10, h11, h12⟩ :=
    h (Fin 6) (makeGraph beta2) (makeGraph beta3) (makeGraph beta9) (makeGraph beta2b) (by simp)
      has_beta2 has_beta3 has_beta9 has_beta2b.1 ex1
  have h1 := (lt_trans h10 (lt_trans h11 h12))
  have ex2 : makeGraph beta2 ∉ ({makeGraph beta2b, makeGraph beta3, makeGraph beta9} : Set (SimpleGraph (Fin 6))) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
    exact ⟨noniso_ne dis,
      different ok_beta2 ok_beta3 (by decide +kernel),
      different ok_beta2 ok_beta9 (by decide +kernel)⟩
  obtain ⟨h20, h21, h22⟩ :=
    h (Fin 6) (makeGraph beta2b) (makeGraph beta3) (makeGraph beta9) (makeGraph beta2) (by simp)
      has_beta2b has_beta3 has_beta9 has_beta2.1 ex2
  have h2 := (lt_trans h20 (lt_trans h21 h22))
  exact lt_asymm h1 h2

-- The two A4 trees have pendant path lengths (2,2,8) and (4,4,4).
theorem refute_claim_7 : ¬ Audit.A7268.claim_7 := by
  intro h
  have dis : ¬ Nonempty (makeGraph a4 ≃g makeGraph a4b) :=
    not_iso ok_a4 ok_a4b 1 3 (by decide +kernel) (by decide +kernel)
  have ex1 : makeGraph a4b ∉ ({makeGraph a1, makeGraph a4, makeGraph a3, makeGraph a2, makeGraph a13, makeGraph a12, makeGraph a11, makeGraph a10, makeGraph a9, makeGraph a8, makeGraph a7, makeGraph a6, makeGraph a5, makeGraph om} : Set (SimpleGraph (Fin 13))) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
    exact ⟨different ok_a4b ok_a1 (by decide +kernel),
      (noniso_ne dis).symm,
      different ok_a4b ok_a3 (by decide +kernel),
      different ok_a4b ok_a2 (by decide +kernel),
      different ok_a4b ok_a13 (by decide +kernel),
      different ok_a4b ok_a12 (by decide +kernel),
      different ok_a4b ok_a11 (by decide +kernel),
      different ok_a4b ok_a10 (by decide +kernel),
      different ok_a4b ok_a9 (by decide +kernel),
      different ok_a4b ok_a8 (by decide +kernel),
      different ok_a4b ok_a7 (by decide +kernel),
      different ok_a4b ok_a6 (by decide +kernel),
      different ok_a4b ok_a5 (by decide +kernel),
      different ok_a4b ok_om (by decide +kernel)⟩
  obtain ⟨_, h11, h12, h13, h14, h15, h16, h17, h18, h19, h110, h111, h112, h113⟩ :=
    h (Fin 13) (makeGraph a1) (makeGraph a4) (makeGraph a3) (makeGraph a2) (makeGraph a13) (makeGraph a12) (makeGraph a11) (makeGraph a10) (makeGraph a9) (makeGraph a8) (makeGraph a7) (makeGraph a6) (makeGraph a5) (makeGraph om) (makeGraph a4b) (by simp)
      has_a1 has_a4 has_a3 has_a2 has_a13 has_a12 has_a11 has_a10 has_a9 has_a8 has_a7 has_a6 has_a5 has_om has_a4b.1 ex1
  have h1 := (lt_trans h11 (lt_trans h12 (lt_trans h13 (lt_trans h14 (lt_trans h15 (lt_trans h16 (lt_trans h17 (lt_trans h18 (lt_trans h19 (lt_trans h110 (lt_trans h111 (lt_trans h112 h113))))))))))))
  have ex2 : makeGraph a4 ∉ ({makeGraph a1, makeGraph a4b, makeGraph a3, makeGraph a2, makeGraph a13, makeGraph a12, makeGraph a11, makeGraph a10, makeGraph a9, makeGraph a8, makeGraph a7, makeGraph a6, makeGraph a5, makeGraph om} : Set (SimpleGraph (Fin 13))) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
    exact ⟨different ok_a4 ok_a1 (by decide +kernel),
      noniso_ne dis,
      different ok_a4 ok_a3 (by decide +kernel),
      different ok_a4 ok_a2 (by decide +kernel),
      different ok_a4 ok_a13 (by decide +kernel),
      different ok_a4 ok_a12 (by decide +kernel),
      different ok_a4 ok_a11 (by decide +kernel),
      different ok_a4 ok_a10 (by decide +kernel),
      different ok_a4 ok_a9 (by decide +kernel),
      different ok_a4 ok_a8 (by decide +kernel),
      different ok_a4 ok_a7 (by decide +kernel),
      different ok_a4 ok_a6 (by decide +kernel),
      different ok_a4 ok_a5 (by decide +kernel),
      different ok_a4 ok_om (by decide +kernel)⟩
  obtain ⟨_, h21, h22, h23, h24, h25, h26, h27, h28, h29, h210, h211, h212, h213⟩ :=
    h (Fin 13) (makeGraph a1) (makeGraph a4b) (makeGraph a3) (makeGraph a2) (makeGraph a13) (makeGraph a12) (makeGraph a11) (makeGraph a10) (makeGraph a9) (makeGraph a8) (makeGraph a7) (makeGraph a6) (makeGraph a5) (makeGraph om) (makeGraph a4) (by simp)
      has_a1 has_a4b has_a3 has_a2 has_a13 has_a12 has_a11 has_a10 has_a9 has_a8 has_a7 has_a6 has_a5 has_om has_a4.1 ex2
  have h2 := (lt_trans h21 (lt_trans h22 (lt_trans h23 (lt_trans h24 (lt_trans h25 (lt_trans h26 (lt_trans h27 (lt_trans h28 (lt_trans h29 (lt_trans h210 (lt_trans h211 (lt_trans h212 h213))))))))))))
  exact lt_asymm h1 h2

end Sub.S8079
