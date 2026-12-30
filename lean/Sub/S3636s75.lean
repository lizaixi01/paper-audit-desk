import Mathlib
import Audit.A3636
import Audit.A3636s75

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s75

open scoped BigOperators

private def bridge_graph {V : Type} (A : Audit.A3636.SgM V)
    (hgraph : Audit.A3636.sgGraph A) : SimpleGraph V where
  Adj i j := A i j ≠ 0
  symm := by
    constructor
    intro i j h
    rw [hgraph.2.1]
    exact h
  loopless := by
    constructor
    intro i h
    exact h (hgraph.1 i)

open Classical in
private noncomputable def bridge_adjMat {V : Type} (G : SimpleGraph V) :
    Audit.A3636.SgM V :=
  fun i j => if G.Adj i j then 1 else 0

private lemma bridge_adjMat_eq_one {V : Type} {G : SimpleGraph V} {i j : V}
    (h : G.Adj i j) : bridge_adjMat G i j = 1 := by
  unfold bridge_adjMat
  exact if_pos h

private lemma bridge_adjMat_eq_zero {V : Type} {G : SimpleGraph V} {i j : V}
    (h : ¬ G.Adj i j) : bridge_adjMat G i j = 0 := by
  unfold bridge_adjMat
  exact if_neg h

private lemma bridge_adjMat_ne_zero {V : Type} {G : SimpleGraph V} {i j : V} :
    bridge_adjMat G i j ≠ 0 ↔ G.Adj i j :=
  ⟨fun hne => by_contra fun hn => hne (bridge_adjMat_eq_zero hn),
   fun hadj hzero => by rw [bridge_adjMat_eq_one hadj] at hzero; exact one_ne_zero hzero⟩

private lemma bridge_adjMat_sgPositive {V : Type} (G : SimpleGraph V) :
    Audit.A3636.sgPositive (bridge_adjMat G) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact bridge_adjMat_eq_zero G.irrefl
  · intro i j
    by_cases h : G.Adj i j
    · have hij : G.Adj j i := by
        apply G.symm.symm
        exact h
      rw [bridge_adjMat_eq_one h, bridge_adjMat_eq_one hij]
    · have h' : ¬ G.Adj j i := fun hji => h (by apply G.symm.symm; exact hji)
      rw [bridge_adjMat_eq_zero h, bridge_adjMat_eq_zero h']
  · intro i j
    by_cases h : G.Adj i j
    · exact Or.inr (Or.inl (bridge_adjMat_eq_one h))
    · exact Or.inl (bridge_adjMat_eq_zero h)
  · intro i j
    by_cases h : G.Adj i j
    · rw [bridge_adjMat_eq_one h]
      norm_num
    · rw [bridge_adjMat_eq_zero h]

private lemma bridge_edge_exists_pair {V : Type} {G : SimpleGraph V}
    (e : { e : Sym2 V // e ∈ G.edgeSet }) :
    ∃ p : V × V, p.1 ≠ p.2 ∧ s(p.1, p.2) = e.1 := by
  have h : ∀ z : Sym2 V, z ∈ G.edgeSet →
      ∃ p : V × V, p.1 ≠ p.2 ∧ s(p.1, p.2) = z := by
    refine Sym2.ind ?_
    intro u v huv
    rw [G.mem_edgeSet] at huv
    have hne : u ≠ v := fun heq => G.irrefl (heq ▸ huv)
    exact ⟨(u, v), hne, rfl⟩
  exact h e.1 e.2

private noncomputable def bridge_pair {V : Type} {G : SimpleGraph V}
    (e : { e : Sym2 V // e ∈ G.edgeSet }) : V × V :=
  Classical.choose (bridge_edge_exists_pair e)

private lemma bridge_pair_ne {V : Type} {G : SimpleGraph V}
    (e : { e : Sym2 V // e ∈ G.edgeSet }) :
    (bridge_pair e).1 ≠ (bridge_pair e).2 :=
  (Classical.choose_spec (bridge_edge_exists_pair e)).1

private lemma bridge_pair_sym2 {V : Type} {G : SimpleGraph V}
    (e : { e : Sym2 V // e ∈ G.edgeSet }) :
    s((bridge_pair e).1, (bridge_pair e).2) = e.1 :=
  (Classical.choose_spec (bridge_edge_exists_pair e)).2

open Classical in
private noncomputable def bridge_incMat {V : Type} (G : SimpleGraph V) :
    Matrix V { e : Sym2 V // e ∈ G.edgeSet } ℝ :=
  fun i e =>
    if i = (bridge_pair e).1 then 1
    else if i = (bridge_pair e).2 then -1
    else 0

private lemma bridge_incMat_sgInc {V : Type} [Fintype V] (G : SimpleGraph V)
    [Fintype { e : Sym2 V // e ∈ G.edgeSet }] :
    Audit.A3636.sgInc (bridge_adjMat G) (bridge_incMat G) := by
  classical
  refine ⟨(bridge_adjMat_sgPositive G).1, ?_, ?_, ?_⟩
  · intro i e
    unfold bridge_incMat
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  · intro e
    have hne : (bridge_pair e).1 ≠ (bridge_pair e).2 := bridge_pair_ne e
    have h_abs : ∀ i : V, |bridge_incMat G i e| =
        (if i = (bridge_pair e).1 then (1 : ℝ) else 0) +
        (if i = (bridge_pair e).2 then (1 : ℝ) else 0) := by
      intro i
      by_cases hi1 : i = (bridge_pair e).1
      · have hi2 : i ≠ (bridge_pair e).2 := fun h => hne (hi1.symm.trans h)
        unfold bridge_incMat
        rw [if_pos hi1, if_pos hi1, if_neg hi2]
        norm_num
      · by_cases hi2 : i = (bridge_pair e).2
        · unfold bridge_incMat
          rw [if_neg hi1, if_pos hi2, if_neg hi1, if_pos hi2]
          norm_num
        · unfold bridge_incMat
          rw [if_neg hi1, if_neg hi2, if_neg hi1, if_neg hi2]
          norm_num
    simp_rw [h_abs]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ i : V, if i = (bridge_pair e).1 then (1 : ℝ) else 0) = 1 := by
      trans (if (bridge_pair e).1 = (bridge_pair e).1 then (1 : ℝ) else 0)
      · apply Finset.sum_eq_single (bridge_pair e).1
        · intro b _ hb; exact if_neg hb
        · intro hmem; cases hmem (Finset.mem_univ _)
      · exact if_pos rfl
    have h2 : (∑ i : V, if i = (bridge_pair e).2 then (1 : ℝ) else 0) = 1 := by
      trans (if (bridge_pair e).2 = (bridge_pair e).2 then (1 : ℝ) else 0)
      · apply Finset.sum_eq_single (bridge_pair e).2
        · intro b _ hb; exact if_neg hb
        · intro hmem; cases hmem (Finset.mem_univ _)
      · exact if_pos rfl
    rw [h1, h2]
    norm_num
  · intro i j hij
    refine ⟨?_, ?_⟩
    · have hterm : ∀ e : { e : Sym2 V // e ∈ G.edgeSet },
          |bridge_incMat G i e| * |bridge_incMat G j e| =
            if e.1 = s(i, j) then (1 : ℝ) else 0 := by
        intro e
        by_cases he : e.1 = s(i, j)
        · have hsym : s((bridge_pair e).1, (bridge_pair e).2) = s(i, j) :=
            (bridge_pair_sym2 e).trans he
          rw [Sym2.eq_iff] at hsym
          rw [if_pos he]
          rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hi1 : i = (bridge_pair e).1 := h1.symm
            have hj1 : j ≠ (bridge_pair e).1 := fun h => hij (h.trans h1).symm
            have hj2 : j = (bridge_pair e).2 := h2.symm
            unfold bridge_incMat
            rw [if_pos hi1, if_neg hj1, if_pos hj2]
            norm_num
          · have hi1 : i ≠ (bridge_pair e).1 := fun h => hij (h.trans h1)
            have hi2 : i = (bridge_pair e).2 := h2.symm
            have hj1 : j = (bridge_pair e).1 := h1.symm
            unfold bridge_incMat
            rw [if_neg hi1, if_pos hi2, if_pos hj1]
            norm_num
        · rw [if_neg he]
          by_cases hi1 : i = (bridge_pair e).1
          · by_cases hj2 : j = (bridge_pair e).2
            · cases he (by rw [← bridge_pair_sym2 e, ← hi1, ← hj2])
            · have hj1 : j ≠ (bridge_pair e).1 := fun h => hij (hi1.trans h.symm)
              unfold bridge_incMat
              rw [if_pos hi1, if_neg hj1, if_neg hj2]
              norm_num
          · by_cases hi2 : i = (bridge_pair e).2
            · by_cases hj1 : j = (bridge_pair e).1
              · cases he (by rw [← bridge_pair_sym2 e, Sym2.eq_swap, ← hi2, ← hj1])
              · have hj2 : j ≠ (bridge_pair e).2 := fun h => hij (hi2.trans h.symm)
                unfold bridge_incMat
                rw [if_neg hi1, if_pos hi2, if_neg hj1, if_neg hj2]
                norm_num
            · unfold bridge_incMat
              rw [if_neg hi1, if_neg hi2]
              norm_num
      simp_rw [hterm]
      by_cases hadj : G.Adj i j
      · let e0 : { e : Sym2 V // e ∈ G.edgeSet } := ⟨s(i, j), G.mem_edgeSet.mpr hadj⟩
        have hsum : (∑ e : { e : Sym2 V // e ∈ G.edgeSet },
            if e.1 = s(i, j) then (1 : ℝ) else 0) = 1 := by
          trans (if e0.1 = s(i, j) then (1 : ℝ) else 0)
          · apply Finset.sum_eq_single e0
            · intro b _ hb
              exact if_neg (fun h => hb (Subtype.ext h))
            · intro hmem; cases hmem (Finset.mem_univ _)
          · exact if_pos rfl
        rw [hsum, bridge_adjMat_eq_one hadj]
        norm_num
      · have hsum : (∑ e : { e : Sym2 V // e ∈ G.edgeSet },
            if e.1 = s(i, j) then (1 : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro e _
          apply if_neg
          intro heq
          apply hadj
          rw [← G.mem_edgeSet, ← heq]
          exact e.2
        rw [hsum, bridge_adjMat_eq_zero hadj]
        norm_num
    · intro e hi hj
      by_cases hi1 : i = (bridge_pair e).1
      · by_cases hj2 : j = (bridge_pair e).2
        · have hadj : G.Adj i j := by
            rw [← G.mem_edgeSet, hi1, hj2, bridge_pair_sym2 e]
            exact e.2
          have hj1 : j ≠ (bridge_pair e).1 := fun h => hij (hi1.trans h.symm)
          unfold bridge_incMat
          rw [if_pos hi1, if_neg hj1, if_pos hj2, bridge_adjMat_eq_one hadj]
          norm_num
        · have hj1 : j ≠ (bridge_pair e).1 := fun h => hij (hi1.trans h.symm)
          cases hj (by unfold bridge_incMat; rw [if_neg hj1, if_neg hj2])
      · by_cases hi2 : i = (bridge_pair e).2
        · by_cases hj1 : j = (bridge_pair e).1
          · have hadj : G.Adj i j := by
              rw [← G.mem_edgeSet, Sym2.eq_swap, hi2, hj1, bridge_pair_sym2 e]
              exact e.2
            unfold bridge_incMat
            rw [if_neg hi1, if_pos hi2, if_pos hj1, bridge_adjMat_eq_one hadj]
            norm_num
          · have hj2 : j ≠ (bridge_pair e).2 := fun h => hij (hi2.trans h.symm)
            cases hj (by unfold bridge_incMat; rw [if_neg hj1, if_neg hj2])
        · cases hi (by unfold bridge_incMat; rw [if_neg hi1, if_neg hi2])

private lemma bridge_abs_eq_one_of_sgEntry {x : ℝ}
    (hx : Audit.A3636.sgEntry x) (hne : x ≠ 0) : |x| = 1 := by
  rcases hx with h0 | h1 | hm1
  · cases hne h0
  · rw [h1, abs_one]
  · rw [hm1, abs_neg, abs_one]

private lemma bridge_abs_le_one_of_sgEntry {x : ℝ}
    (hx : Audit.A3636.sgEntry x) : |x| ≤ 1 := by
  rcases hx with h0 | h1 | hm1
  · rw [h0, abs_zero]; norm_num
  · rw [h1, abs_one]
  · rw [hm1, abs_neg, abs_one]

private lemma bridge_inc_edge_pair {V E : Type} [Fintype V] [Fintype E]
    (A : Audit.A3636.SgM V) (H : Matrix V E ℝ)
    (hinc : Audit.A3636.sgInc A H) (e : E) :
    ∃ u v : V, u ≠ v ∧ (∀ i : V, H i e ≠ 0 ↔ i = u ∨ i = v) ∧
      s(u, v) ∈ (bridge_graph A hinc.1).edgeSet := by
  classical
  let S : Finset V := Finset.univ.filter (fun i : V => H i e ≠ 0)
  have hS_abs : ∀ i : V, |H i e| = if i ∈ S then (1 : ℝ) else 0 := by
    intro i
    by_cases hi : H i e = 0
    · have hni : i ∉ S := by simp [S, hi]
      rw [if_neg hni, hi, abs_zero]
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [if_pos hiS]
      exact bridge_abs_eq_one_of_sgEntry (hinc.2.1 i e) hi
  have hcard_real : (S.card : ℝ) = 2 := by
    have h2 : ∑ i : V, |H i e| = 2 := hinc.2.2.1 e
    simp_rw [hS_abs] at h2
    have hfilt : Finset.univ.filter (fun i : V => i ∈ S) = S := by ext; simp
    have hsum : (∑ i : V, if i ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
      rw [← Finset.sum_filter, hfilt]
      simp [Finset.sum_const]
    linarith
  have hcard : S.card = 2 := by exact_mod_cast hcard_real
  rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, hSuv⟩
  have hu_abs : |H u e| = 1 := by
    rw [hS_abs u, if_pos (by rw [hSuv]; simp)]
  have hv_abs : |H v e| = 1 := by
    rw [hS_abs v, if_pos (by rw [hSuv]; simp)]
  have hadj : (bridge_graph A hinc.1).Adj u v := by
    have hsum : (∑ e' : E, |H u e'| * |H v e'|) = |A u v| :=
      (hinc.2.2.2 u v huv).1
    have hle : |H u e| * |H v e| ≤ ∑ e' : E, |H u e'| * |H v e'| := by
      apply Finset.single_le_sum (f := fun e' : E => |H u e'| * |H v e'|) (a := e)
      · intro e' _
        exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
      · exact Finset.mem_univ e
    rw [hu_abs, hv_abs, one_mul, hsum] at hle
    intro hzero
    rw [hzero, abs_zero] at hle
    linarith
  refine ⟨u, v, huv, ?_, ?_⟩
  · intro i
    have hiS : H i e ≠ 0 ↔ i ∈ S := by simp [S]
    rw [hiS, hSuv]
    simp [Finset.mem_insert, Finset.mem_singleton]
  · rw [SimpleGraph.mem_edgeSet]
    exact hadj

private lemma bridge_card_edges_eq_graphSize {V E : Type} [Fintype V] [Fintype E]
    (A : Audit.A3636.SgM V) (H : Matrix V E ℝ)
    (hinc : Audit.A3636.sgInc A H) :
    Fintype.card E = Audit.A3636s75.graphSize (bridge_graph A hinc.1) := by
  classical
  let G := bridge_graph A hinc.1
  let f : E → { e : Sym2 V // e ∈ G.edgeSet } := fun e =>
    let u := Classical.choose (bridge_inc_edge_pair A H hinc e)
    let v := Classical.choose (Classical.choose_spec (bridge_inc_edge_pair A H hinc e))
    have hspec := Classical.choose_spec
      (Classical.choose_spec (bridge_inc_edge_pair A H hinc e))
    ⟨s(u, v), hspec.2.2⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro e1 e2 heq
      by_contra hne
      let u1 := Classical.choose (bridge_inc_edge_pair A H hinc e1)
      let v1 := Classical.choose (Classical.choose_spec (bridge_inc_edge_pair A H hinc e1))
      have hs1 := Classical.choose_spec
        (Classical.choose_spec (bridge_inc_edge_pair A H hinc e1))
      let u2 := Classical.choose (bridge_inc_edge_pair A H hinc e2)
      let v2 := Classical.choose (Classical.choose_spec (bridge_inc_edge_pair A H hinc e2))
      have hs2 := Classical.choose_spec
        (Classical.choose_spec (bridge_inc_edge_pair A H hinc e2))
      have hsym : s(u1, v1) = s(u2, v2) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      have hu1_e1 : |H u1 e1| = 1 :=
        bridge_abs_eq_one_of_sgEntry (hinc.2.1 u1 e1) ((hs1.2.1 u1).mpr (Or.inl rfl))
      have hv1_e1 : |H v1 e1| = 1 :=
        bridge_abs_eq_one_of_sgEntry (hinc.2.1 v1 e1) ((hs1.2.1 v1).mpr (Or.inr rfl))
      have hu1_e2 : |H u1 e2| = 1 := by
        apply bridge_abs_eq_one_of_sgEntry (hinc.2.1 u1 e2)
        apply (hs2.2.1 u1).mpr
        rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr h1
      have hv1_e2 : |H v1 e2| = 1 := by
        apply bridge_abs_eq_one_of_sgEntry (hinc.2.1 v1 e2)
        apply (hs2.2.1 v1).mpr
        rcases hsym with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr h2
        · exact Or.inl h2
      have hsum : (∑ e : E, |H u1 e| * |H v1 e|) = |A u1 v1| :=
        (hinc.2.2.2 u1 v1 hs1.1).1
      have hle_two : |H u1 e1| * |H v1 e1| + |H u1 e2| * |H v1 e2| ≤
          ∑ e : E, |H u1 e| * |H v1 e| := by
        have hsub : ({e1, e2} : Finset E) ⊆ Finset.univ := Finset.subset_univ _
        have hle : ∑ e ∈ ({e1, e2} : Finset E), |H u1 e| * |H v1 e| ≤
            ∑ e ∈ Finset.univ, |H u1 e| * |H v1 e| := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro e _ _
          exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
        rwa [Finset.sum_pair hne] at hle
      have hA_le : |A u1 v1| ≤ 1 := bridge_abs_le_one_of_sgEntry (hinc.1.2.2 u1 v1)
      rw [hu1_e1, hv1_e1, hu1_e2, hv1_e2, hsum] at hle_two
      linarith
    · intro x
      rcases bridge_edge_exists_pair x with ⟨⟨a, b⟩, hab, hx⟩
      have hadj : G.Adj a b := by
        rw [← SimpleGraph.mem_edgeSet, hx]
        exact x.2
      have hA1 : |A a b| = 1 :=
        bridge_abs_eq_one_of_sgEntry (hinc.1.2.2 a b) hadj
      have hsum : (∑ e : E, |H a e| * |H b e|) = 1 := by
        rw [(hinc.2.2.2 a b hab).1, hA1]
      have hex : ∃ e : E, |H a e| * |H b e| ≠ 0 := by
        by_contra hnone
        push_neg at hnone
        have hzero : (∑ e : E, |H a e| * |H b e|) = 0 :=
          Finset.sum_eq_zero (fun e _ => hnone e)
        linarith
      rcases hex with ⟨e, he⟩
      have ha : H a e ≠ 0 := fun h => he (by rw [h, abs_zero, zero_mul])
      have hb : H b e ≠ 0 := fun h => he (by rw [h, abs_zero, mul_zero])
      refine ⟨e, Subtype.ext ?_⟩
      let u := Classical.choose (bridge_inc_edge_pair A H hinc e)
      let v := Classical.choose (Classical.choose_spec (bridge_inc_edge_pair A H hinc e))
      have hs := Classical.choose_spec
        (Classical.choose_spec (bridge_inc_edge_pair A H hinc e))
      have hauv : a = u ∨ a = v := (hs.2.1 a).mp ha
      have hbuv : b = u ∨ b = v := (hs.2.1 b).mp hb
      change s(u, v) = x.1
      rw [← hx]
      clear hx
      rcases hauv with rfl | rfl <;> rcases hbuv with rfl | rfl
      · cases hab rfl
      · rfl
      · exact Sym2.eq_swap
      · cases hab rfl
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.ofBijective f hf_bij)

private lemma bridge_reachable_iff_reflTransGen {V : Type}
    (A : Audit.A3636.SgM V) (G : SimpleGraph V)
    (hadj : ∀ u v, G.Adj u v ↔ A u v ≠ 0) (u v : V) :
    G.Reachable u v ↔ Relation.ReflTransGen (fun x y => A x y ≠ 0) u v := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | cons h _ ih => exact Relation.ReflTransGen.head ((hadj _ _).mp h) ih
  · intro h
    induction h with
    | refl => exact ⟨.nil⟩
    | tail _ hbc ih =>
      rcases ih with ⟨w⟩
      exact ⟨SimpleGraph.Walk.append w (.cons ((hadj _ _).mpr hbc) .nil)⟩

private lemma bridge_sgC_eq_numComponents {V : Type}
    (A : Audit.A3636.SgM V) (G : SimpleGraph V)
    (hadj : ∀ u v, G.Adj u v ↔ A u v ≠ 0) :
    Audit.A3636.sgC A = Audit.A3636s75.numComponents G := by
  let f : G.ConnectedComponent → { s : Set V // Audit.A3636.sgComp A s } :=
    fun c =>
      let i := Classical.choose c.exists_rep
      ⟨{ j | Relation.ReflTransGen (fun v w => A v w ≠ 0) i j }, ⟨i, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro c1 c2 heq
      let i1 := Classical.choose c1.exists_rep
      let i2 := Classical.choose c2.exists_rep
      have h1 : G.connectedComponentMk i1 = c1 := by
        first | exact Classical.choose_spec c1.exists_rep
              | exact (Classical.choose_spec c1.exists_rep).symm
      have h2 : G.connectedComponentMk i2 = c2 := by
        first | exact Classical.choose_spec c2.exists_rep
              | exact (Classical.choose_spec c2.exists_rep).symm
      have hset : { j | Relation.ReflTransGen (fun v w => A v w ≠ 0) i1 j } =
          { j | Relation.ReflTransGen (fun v w => A v w ≠ 0) i2 j } :=
        congrArg Subtype.val heq
      have hmem : i2 ∈ { j | Relation.ReflTransGen (fun v w => A v w ≠ 0) i1 j } := by
        rw [hset]
        exact Relation.ReflTransGen.refl
      have hreach : G.Reachable i1 i2 :=
        (bridge_reachable_iff_reflTransGen A G hadj i1 i2).mpr hmem
      rw [← h1, ← h2, SimpleGraph.ConnectedComponent.eq]
      exact hreach
    · rintro ⟨s, i, rfl⟩
      let c := G.connectedComponentMk i
      let i' := Classical.choose c.exists_rep
      have hc : G.connectedComponentMk i' = G.connectedComponentMk i := by
        first | exact Classical.choose_spec c.exists_rep
              | exact (Classical.choose_spec c.exists_rep).symm
      have hreach : G.Reachable i' i := SimpleGraph.ConnectedComponent.eq.mp hc
      have hrt1 : Relation.ReflTransGen (fun v w => A v w ≠ 0) i' i :=
        (bridge_reachable_iff_reflTransGen A G hadj i' i).mp hreach
      have hrt2 : Relation.ReflTransGen (fun v w => A v w ≠ 0) i i' :=
        (bridge_reachable_iff_reflTransGen A G hadj i i').mp hreach.symm
      refine ⟨c, Subtype.ext ?_⟩
      ext j
      exact ⟨fun hj => hrt2.trans hj, fun hj => hrt1.trans hj⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm

private lemma bridge_range_succ_cons (m : ℕ) :
    List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    calc List.range (k + 1 + 1)
        = List.range (k + 1) ++ [k + 1] := by rw [List.range_succ]
      _ = (0 :: (List.range k).map (· + 1)) ++ [k + 1] := by rw [ih]
      _ = 0 :: ((List.range k).map (· + 1) ++ [k + 1]) := rfl
      _ = 0 :: (List.range k ++ [k]).map (· + 1) := by rw [List.map_append]; rfl
      _ = 0 :: (List.range (k + 1)).map (· + 1) := by rw [← List.range_succ]

private lemma bridge_list_map_congr {α β : Type} {f g : α → β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.map f = l.map g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, List.map_cons, h x (List.Mem.head _),
        bridge_list_map_congr xs (fun y hy => h y (List.Mem.tail _ hy))]

private lemma bridge_inj_of_nodup_map {α : Type} {f : ℕ → α} :
    ∀ (l : List ℕ), (l.map f).Nodup → ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j
  | [], _, _, hi, _, _, _ => by cases hi
  | x :: xs, h, i, hi, j, hj, hfeq => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hi with rfl | hi'
    · rcases List.mem_cons.mp hj with rfl | hj'
      · rfl
      · cases h.1 (List.mem_map.mpr ⟨j, hj', hfeq.symm⟩)
    · rcases List.mem_cons.mp hj with rfl | hj'
      · cases h.1 (List.mem_map.mpr ⟨i, hi', hfeq⟩)
      · exact bridge_inj_of_nodup_map xs h.2 i hi' j hj' hfeq

private lemma bridge_nodup_map_of_inj {α : Type} {f : ℕ → α} :
    ∀ (l : List ℕ), l.Nodup → (∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j) →
      (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hl, hinj => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, bridge_nodup_map_of_inj xs hl.2
      (fun i hi j hj => hinj i (List.Mem.tail _ hi) j (List.Mem.tail _ hj))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hyx⟩
    exact hl.1 (hinj y (List.Mem.tail _ hy) x (List.Mem.head _) hyx ▸ hy)

private lemma bridge_nodup_range : ∀ n : ℕ, (List.range n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    rw [bridge_range_succ_cons, List.nodup_cons]
    refine ⟨fun h => ?_, bridge_nodup_map_of_inj (List.range n) (bridge_nodup_range n)
      (fun i _ j _ heq => by omega)⟩
    rcases List.mem_map.mp h with ⟨y, _, hy⟩
    omega

private lemma bridge_walk_support {V : Type} {G : SimpleGraph V} :
    ∀ {a b : V} (p : G.Walk a b),
      p.support = (List.range (p.length + 1)).map (SimpleGraph.Walk.getVert p)
  | _, _, .nil => rfl
  | _, _, .cons _ q => by
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.length_cons,
        bridge_range_succ_cons, List.map_cons, List.map_map]
    congr 1
    exact bridge_walk_support q

private lemma bridge_step {V : Type} (G : SimpleGraph V) (n : ℕ) (v : ℕ → V)
    (hstep : ∀ i < n, G.Adj (v i) (v (i + 1))) (m : ℕ) (hm : m+1 ≤ n) :
    G.Adj (v (n - (m + 1))) (v (n - m)) := by
  have heq : n - (m + 1) + 1 = n - m := by omega
  rw [← heq]
  exact hstep _ (by omega)

private noncomputable def bridge_walkSeg {V : Type} (G : SimpleGraph V) (n : ℕ) (v : ℕ → V)
    (hstep : ∀ i < n, G.Adj (v i) (v (i + 1))) :
    ∀ (m : ℕ), m ≤ n → G.Walk (v (n - m)) (v n) :=
  Nat.rec (motive := fun m => m ≤ n → G.Walk (v (n - m)) (v n))
    (fun _ => .nil)
    (fun m ih hm => .cons (bridge_step G n v hstep m hm) (ih (Nat.le_of_succ_le hm)))

private lemma bridge_walkSeg_succ {V : Type} (G : SimpleGraph V) (n : ℕ) (v : ℕ → V)
    (hstep : ∀ i < n, G.Adj (v i) (v (i + 1))) (m : ℕ) (hm : m+1 ≤ n) :
    bridge_walkSeg G n v hstep (m+1) hm =
      .cons (bridge_step G n v hstep m hm) (bridge_walkSeg G n v hstep m (Nat.le_of_succ_le hm)) := rfl

private lemma bridge_walkSeg_length {V : Type} (G : SimpleGraph V) (n : ℕ)
    (v : ℕ → V) (hstep : ∀ i < n, G.Adj (v i) (v (i + 1))) :
    ∀ (m : ℕ) (hm : m ≤ n), (bridge_walkSeg G n v hstep m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [bridge_walkSeg_succ, SimpleGraph.Walk.length_cons]
    rw [bridge_walkSeg_length G n v hstep m (Nat.le_of_succ_le hm)]

private lemma bridge_walkSeg_support {V : Type} (G : SimpleGraph V) (n : ℕ)
    (v : ℕ → V) (hstep : ∀ i < n, G.Adj (v i) (v (i + 1))) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (bridge_walkSeg G n v hstep m hm).support =
        (List.range (m + 1)).map (fun i => v (n - m + i))
  | 0, _ => rfl
  | m + 1, hm => by
    rw [bridge_walkSeg_succ, SimpleGraph.Walk.support_cons,
      bridge_range_succ_cons (m+1), List.map_cons, List.map_map]
    change v (n - (m + 1)) ::
        (bridge_walkSeg G n v hstep m (Nat.le_of_succ_le hm)).support =
      v (n - (m + 1)) ::
        (List.range (m+1)).map (fun i => v (n - (m + 1) + (i + 1)))
    rw [bridge_walkSeg_support G n v hstep m (Nat.le_of_succ_le hm)]
    apply congrArg (List.cons _)
    apply bridge_list_map_congr
    intro i _
    apply congrArg v
    omega

private lemma bridge_walkSeg_edges {V : Type} (G : SimpleGraph V) (n : ℕ)
    (v : ℕ → V) (hstep : ∀ i < n, G.Adj (v i) (v (i + 1))) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (bridge_walkSeg G n v hstep m hm).edges =
        (List.range m).map (fun i => s(v (n - m + i), v (n - m + i + 1)))
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [bridge_walkSeg_succ, SimpleGraph.Walk.edges_cons,
      bridge_range_succ_cons, List.map_cons, List.map_map]
    have hhead : s(v (n - (m + 1)), v (n - m)) =
        s(v (n - (m + 1) + 0), v (n - (m + 1) + 0 + 1)) := by
      have ha : n - (m + 1) = n - (m + 1) + 0 := by omega
      have hb : n - m = n - (m + 1) + 0 + 1 := by omega
      rw [hb]
      rfl
    rw [hhead, bridge_walkSeg_edges G n v hstep m (Nat.le_of_succ_le hm)]
    apply congrArg (List.cons _)
    apply bridge_list_map_congr
    intro i _
    have ha : n - m + i = n - (m + 1) + (i + 1) := by omega
    have hb : n - m + i + 1 = n - (m + 1) + (i + 1) + 1 := by omega
    simp only [Function.comp_apply]
    rw [ha]

private lemma bridge_isCycle_of_eq {V : Type} {G : SimpleGraph V} {u a b : V}
    (p : G.Walk a b) (ha : a = u) (hb : b = u)
    (he : p.edges.Nodup) (hlen : 0 < p.length) (hs : p.support.tail.Nodup) :
    (ha ▸ hb ▸ p).IsCycle := by
  subst ha
  subst hb
  exact {
    edges_nodup := he
    ne_nil := fun h => by subst h; cases hlen
    support_nodup := hs
  }

private lemma bridge_sgAcyclic_iff_isAcyclic {V : Type}
    (A : Audit.A3636.SgM V) (G : SimpleGraph V)
    (hadj : ∀ u v, G.Adj u v ↔ A u v ≠ 0) :
    Audit.A3636.sgAcyclic A ↔ G.IsAcyclic := by
  constructor
  · intro hacyc u c hc
    have hlen : 3 ≤ c.length := by
      cases c with
      | nil => cases hc.ne_nil rfl
      | cons h1 c1 =>
        cases c1 with
        | nil => cases G.irrefl h1
        | cons h2 c2 =>
          cases c2 with
          | nil =>
            have hed := hc.edges_nodup
            rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons,
                SimpleGraph.Walk.edges_nil, List.nodup_cons, List.mem_singleton] at hed
            cases hed.1 Sym2.eq_swap
          | cons _ _ =>
            simp only [SimpleGraph.Walk.length_cons]
            omega
    let n := c.length
    let v := SimpleGraph.Walk.getVert c
    have hsupp : c.support.tail = (List.range n).map (fun i => v (i + 1)) := by
      have hs := bridge_walk_support c
      rw [bridge_range_succ_cons, List.map_cons, List.map_map] at hs
      rw [hs]
      rfl
    have hnodup : ((List.range n).map (fun i => v (i + 1))).Nodup := by
      rw [← hsupp]
      exact hc.support_nodup
    have hv0n : v n = v 0 := by
      change SimpleGraph.Walk.getVert c c.length = SimpleGraph.Walk.getVert c 0
      rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    have hinj : Set.InjOn v (Set.Iio n) := by
      intro i hi j hj hveq
      have hi' : i < n := hi
      have hj' : j < n := hj
      have hmapinj := bridge_inj_of_nodup_map (List.range n) hnodup
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j0 =>
          have hn1 : n - 1 ∈ List.range n := List.mem_range.mpr (by omega)
          have hj0 : j0 ∈ List.range n := List.mem_range.mpr (by omega)
          have hfeq : v ((n - 1) + 1) = v (j0 + 1) := by
            have hn_eq : (n - 1) + 1 = n := by omega
            rw [hn_eq, hv0n]
            exact hveq
          have heq := hmapinj (n - 1) hn1 j0 hj0 hfeq
          omega
      | succ i0 =>
        cases j with
        | zero =>
          have hi0 : i0 ∈ List.range n := List.mem_range.mpr (by omega)
          have hn1 : n - 1 ∈ List.range n := List.mem_range.mpr (by omega)
          have hfeq : v (i0 + 1) = v ((n - 1) + 1) := by
            have hn_eq : (n - 1) + 1 = n := by omega
            rw [hn_eq, hv0n]
            exact hveq
          have heq := hmapinj i0 hi0 (n - 1) hn1 hfeq
          omega
        | succ j0 =>
          have hi0 : i0 ∈ List.range n := List.mem_range.mpr (by omega)
          have hj0 : j0 ∈ List.range n := List.mem_range.mpr (by omega)
          have heq := hmapinj i0 hi0 j0 hj0 hveq
          omega
    have hstep : ∀ i < n, A (v i) (v (i + 1)) ≠ 0 := by
      intro i hi
      exact (hadj _ _).mp (SimpleGraph.Walk.adj_getVert_succ c hi)
    exact hacyc n v ⟨hlen, hv0n, hinj, hstep⟩
  · intro hforest n v ⟨hlen, hv0n, hinj, hstep⟩
    have hinj' : ∀ {a b : ℕ}, a < n → b < n → v a = v b → a = b := by
      intro a ha b hb hab
      apply hinj <;> assumption
    have hGstep : ∀ i < n, G.Adj (v i) (v (i + 1)) :=
      fun i hi => (hadj _ _).mpr (hstep i hi)
    let c0 := bridge_walkSeg G n v hGstep n (le_refl n)
    have hc0_len : c0.length = n := bridge_walkSeg_length G n v hGstep n (le_refl n)
    have hpos_len : 0 < c0.length := by omega
    have hc0_edges : c0.edges = (List.range n).map (fun i => s(v i, v (i + 1))) := by
      rw [bridge_walkSeg_edges G n v hGstep n (le_refl n)]
      apply bridge_list_map_congr
      intro i _
      rw [Nat.sub_self, Nat.zero_add]
    have hc0_supp_tail : c0.support.tail = (List.range n).map (fun i => v (i + 1)) := by
      have hs := bridge_walkSeg_support G n v hGstep n (le_refl n)
      have hs' : c0.support = (List.range (n + 1)).map v := by
        rw [hs]
        apply bridge_list_map_congr
        intro i _
        rw [Nat.sub_self, Nat.zero_add]
      rw [bridge_range_succ_cons, List.map_cons, List.map_map] at hs'
      rw [hs']
      rfl
    have he_nodup : c0.edges.Nodup := by
      rw [hc0_edges]
      apply bridge_nodup_map_of_inj (List.range n) (bridge_nodup_range n)
      intro i hi j hj hseq
      rw [List.mem_range] at hi hj
      rw [Sym2.eq_iff] at hseq
      rcases hseq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hinj' hi hj h1
      · by_cases hj1 : j + 1 < n
        · have hij1 : i = j + 1 := hinj' hi hj1 h1
          by_cases hi1 : i + 1 < n
          · have hi1j : i + 1 = j := hinj' hi1 hj h2
            omega
          · have hi1n : i + 1 = n := by omega
            have hv0 : v 0 = v j := by
              rw [← hv0n, ← hi1n]
              exact h2
            have h0j : 0 = j := hinj' (by omega) hj hv0
            omega
        · have hj1n : j + 1 = n := by omega
          have hi0v : v i = v 0 := by
            rw [← hv0n, ← hj1n]
            exact h1
          have hi0 : i = 0 := hinj' hi (by omega) hi0v
          have h1j : 1 = j := hinj' (by omega) hj (by rw [hi0] at h2; exact h2)
          omega
    have hs_nodup : c0.support.tail.Nodup := by
      rw [hc0_supp_tail]
      apply bridge_nodup_map_of_inj (List.range n) (bridge_nodup_range n)
      intro i hi j hj hveq
      rw [List.mem_range] at hi hj
      by_cases hi1 : i + 1 < n <;> by_cases hj1 : j + 1 < n
      · have heq := hinj' hi1 hj1 hveq
        omega
      · have hj1n : j + 1 = n := by omega
        have hveq' : v (i + 1) = v 0 := by rw [← hv0n, ← hj1n]; exact hveq
        have heq := hinj' hi1 (by omega) hveq'
        omega
      · have hi1n : i + 1 = n := by omega
        have hveq' : v 0 = v (j + 1) := by rw [← hv0n, ← hi1n]; exact hveq
        have heq := hinj' (by omega) hj1 hveq'
        omega
      · omega
    have hstart : v (n - n) = v 0 := by rw [Nat.sub_self]
    exact hforest (hstart ▸ hv0n ▸ c0)
      (bridge_isCycle_of_eq c0 hstart hv0n he_nodup hpos_len hs_nodup)

theorem solution : Audit.A3636.claim_75 ↔ Audit.A3636s75.claim_1 := by
  constructor
  · intro h75 V instV G
    haveI : Finite (Sym2 V) :=
      Finite.of_surjective (fun p : V × V => s(p.1, p.2))
        (by refine Sym2.ind ?_; intro a b; exact ⟨(a, b), rfl⟩)
    let E := { e : Sym2 V // e ∈ G.edgeSet }
    letI : Fintype E := Fintype.ofFinite E
    let A := bridge_adjMat G
    let H := bridge_incMat G
    have h75_app := h75 V E A H (bridge_adjMat_sgPositive G) (bridge_incMat_sgInc G)
    have hcardE : Fintype.card E = Audit.A3636s75.graphSize G :=
      Nat.card_eq_fintype_card.symm
    have hcardV : Fintype.card V = Audit.A3636s75.graphOrder G :=
      Nat.card_eq_fintype_card.symm
    have hcomp : Audit.A3636.sgC A = Audit.A3636s75.numComponents G :=
      bridge_sgC_eq_numComponents A G (fun _ _ => (bridge_adjMat_ne_zero).symm)
    have hacyc : Audit.A3636.sgAcyclic A ↔ Audit.A3636s75.isForest G :=
      bridge_sgAcyclic_iff_isAcyclic A G (fun _ _ => (bridge_adjMat_ne_zero).symm)
    have hlhs : Fintype.card E + Audit.A3636.sgC A = Fintype.card V ↔
        (Audit.A3636s75.graphSize G : ℤ) - (Audit.A3636s75.graphOrder G : ℤ) +
          (Audit.A3636s75.numComponents G : ℤ) = 0 := by
      rw [hcardE, hcardV, hcomp]
      constructor <;> intro h <;> omega
    exact hlhs.symm.trans (h75_app.trans hacyc)
  · intro h1 V E instV instE A H hpos hinc
    let G := bridge_graph A hpos.1
    have h1_app := h1 G
    have hcardE : Fintype.card E = Audit.A3636s75.graphSize G :=
      bridge_card_edges_eq_graphSize A H hinc
    have hcardV : Fintype.card V = Audit.A3636s75.graphOrder G :=
      Nat.card_eq_fintype_card.symm
    have hcomp : Audit.A3636.sgC A = Audit.A3636s75.numComponents G :=
      bridge_sgC_eq_numComponents A G (fun _ _ => Iff.rfl)
    have hacyc : Audit.A3636.sgAcyclic A ↔ Audit.A3636s75.isForest G :=
      bridge_sgAcyclic_iff_isAcyclic A G (fun _ _ => Iff.rfl)
    have hlhs : Fintype.card E + Audit.A3636.sgC A = Fintype.card V ↔
        (Audit.A3636s75.graphSize G : ℤ) - (Audit.A3636s75.graphOrder G : ℤ) +
          (Audit.A3636s75.numComponents G : ℤ) = 0 := by
      rw [hcardE, hcardV, hcomp]
      constructor <;> intro h <;> omega
    exact hlhs.trans (h1_app.trans hacyc.symm)

end Sub.S3636s75
