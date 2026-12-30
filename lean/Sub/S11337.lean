import Mathlib
import Audit.A3591

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11337

open Audit.A3591 Finset SimpleGraph
open scoped Classical Matrix

-- The support graph forgets the signs and retains exactly the nonzero entries.
def forestGraph {V : Type} {A : SgM V} (h : sgGraph A) : SimpleGraph V where
  Adj i j := A i j ≠ 0
  symm := ⟨fun i j hij => by rw [h.2.1]; exact hij⟩
  loopless := ⟨fun i hii => hii (h.1 i)⟩

lemma forestAcyclic {V : Type} {A : SgM V} {G : SimpleGraph V}
    (h : ∀ i j, G.Adj i j ↔ A i j ≠ 0) : sgAcyclic A ↔ G.IsAcyclic := by
  constructor
  · intro ha x p hp
    apply ha p.length p.getVert
    refine ⟨hp.three_le_length, by rw [p.getVert_length, p.getVert_zero], ?_,
      fun i hi => (h _ _).mp (p.adj_getVert_succ hi)⟩
    exact hp.getVert_injOn'.mono (fun i hi => Nat.le_sub_one_of_lt hi)
  · intro ha n v hc
    obtain ⟨hn, hend, hinj, hedges⟩ := hc
    have key {i j : Fin n} (he : (j - i).val = 1) : G.Adj (v i) (v j) := by
      apply (h _ _).mpr
      have e := hedges i i.isLt
      by_cases hij : j < i
      · rw [Fin.coe_sub_iff_lt.mpr hij] at he
        rw [show i.val + 1 = n by omega, hend] at e
        rw [show j.val = 0 by omega]
        exact e
      · rw [Fin.sub_val_of_le (le_of_not_gt hij)] at he
        rw [show j.val = i.val + 1 by omega]
        exact e
    apply (SimpleGraph.isAcyclic_iff_free_cycleGraph.mp ha) n hn
    refine ⟨⟨fun i => v i, fun hij => ?_⟩, fun i j hij => ?_⟩
    · exact (SimpleGraph.cycleGraph_adj'.mp hij).elim (fun e => (key e).symm) key
    · exact Fin.ext (hinj i.isLt j.isLt hij)

lemma forestSupp {V : Type} {A : SgM V} {G : SimpleGraph V}
    (hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0)) (v : V) :
    (G.connectedComponentMk v).supp =
      {j | Relation.ReflTransGen (fun i j => A i j ≠ 0) v j} := by
  ext j
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm, hr]
  rfl

lemma forestComponent {V : Type} {A : SgM V} {G : SimpleGraph V}
    (hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0))
    (c : G.ConnectedComponent) : sgComp A c.supp := by
  induction c using ConnectedComponent.ind with
  | _ i => exact ⟨i, forestSupp hr i⟩

lemma forestComponentCount {V : Type} {A : SgM V} {G : SimpleGraph V}
    (hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0)) :
    Nat.card G.ConnectedComponent = sgC A := by
  let f : G.ConnectedComponent → {s : Set V // sgComp A s} :=
    fun c => ⟨c.supp, forestComponent hr c⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · exact fun _ _ e => ConnectedComponent.supp_injective (congrArg Subtype.val e)
  · rintro ⟨s, i, he⟩
    exact ⟨G.connectedComponentMk i, Subtype.ext ((forestSupp hr i).trans he.symm)⟩

lemma forestDegree {V : Type} [Fintype V] {A : SgM V} (h : sgGraph A) (x : V) :
    sgDeg A x = ((forestGraph h).degree x : ℝ) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, ← sum_boole]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rcases h.2.2 x y with e | e | e <;> norm_num [forestGraph, e]

lemma forestSizeEdges {V : Type} [Fintype V] {A : SgM V} (h : sgGraph A) :
    sgSize A = ((forestGraph h).edgeSet.ncard : ℝ) := by
  unfold sgSize
  simp_rw [forestDegree h]
  rw [← Nat.cast_sum, sum_degrees_eq_twice_card_edges, edgeFinset_card,
    ← Nat.card_eq_fintype_card, Nat.cast_mul, Nat.cast_ofNat]
  change 2 * ((forestGraph h).edgeSet.ncard : ℝ) / 2 = _
  ring

lemma forestIncSize {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {H : Matrix V E ℝ} (h : sgInc A H) : sgSize A = Fintype.card E := by
  have he := Matrix.trace_mul_comm H Hᵀ
  rw [prove_claim_43 V E A H h, sgL, sgD, Matrix.trace_sub, Matrix.trace_diagonal] at he
  have hd : A.trace = 0 := by simp [Matrix.trace, Matrix.diag_apply, h.1.1]
  have he' : (Hᵀ * H).trace = ∑ _ : E, (2 : ℝ) := by
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [fun i => (sgAbs (h.2.1 i e)).1, h.2.2.1]
  rw [hd, sub_zero, he', Finset.sum_const, nsmul_eq_mul, card_univ] at he
  rw [sgSize, he]
  ring

-- Equality holds precisely when a spanning forest already uses every edge.
lemma forestEquality {V : Type} [Fintype V] {A : SgM V} (h : sgGraph A) :
    (forestGraph h).edgeSet.ncard + sgC A = Fintype.card V ↔ sgAcyclic A := by
  let G := forestGraph h
  have hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0) :=
    SimpleGraph.reachable_eq_reflTransGen
  rw [forestAcyclic (G := G) (A := A) (fun _ _ => Iff.rfl), ← Nat.card_eq_fintype_card]
  constructor
  · intro he
    obtain ⟨F, hle, hf, hre⟩ := SimpleGraph.exists_isAcyclic_reachable_eq_le (G := G)
    have hcard := hf.ncard_edgeSet_add_card_connectedComponent
    rw [forestComponentCount (hre.trans hr)] at hcard
    have eq : F = G := by
      apply SimpleGraph.edgeSet_injective
      exact Set.eq_of_subset_of_ncard_le (edgeSet_mono hle)
        (Nat.le_of_eq (Nat.add_right_cancel (he.trans hcard.symm)))
    exact eq ▸ hf
  · intro ha
    rw [← forestComponentCount hr]
    exact ha.ncard_edgeSet_add_card_connectedComponent

-- [REPAIR] The forest criterion in the proof of Corollary 4.14 is a
-- graph identity. It holds in both directions without the surrounding
-- regularity or positive-degree assumptions, including isolated vertices
-- and the empty graph. We write m + c(G) = n to avoid truncated subtraction.
theorem prove_claim_75 : Audit.A3591.claim_75 := by
  intro V E _ _ A H _ h
  have he : (forestGraph h.1).edgeSet.ncard = Fintype.card E := by
    exact_mod_cast (forestSizeEdges h.1).symm.trans (forestIncSize h)
  rw [← he]
  exact forestEquality h.1

-- An edge deficit in the whole graph forces an edge deficit in at least
-- one connected component. The connected lower bound is sharp there.
lemma forestTreeComponent {V : Type} [Fintype V] {A : SgM V}
    (h : sgGraph A) (hsmall : sgSize A < Fintype.card V) : sgTreeComp A := by
  let G := forestGraph h
  let _ := Fintype.ofFinite G.ConnectedComponent
  have hsum : (∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard) <
      ∑ c : G.ConnectedComponent, c.supp.ncard := by
    rw [sum_connectedComponent_ncard_edgeSet, sum_connectedComponent_ncard_supp,
      Nat.card_eq_fintype_card]
    rw [forestSizeEdges h] at hsmall
    exact_mod_cast hsmall
  obtain ⟨c, _, hc⟩ := Finset.exists_lt_of_sum_lt hsum
  have ht : c.toSimpleGraph.IsTree := by
    refine SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨c.connected_toSimpleGraph, le_antisymm ?_ c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one⟩
    exact hc
  have hr : G.Reachable = Relation.ReflTransGen (fun i j => A i j ≠ 0) :=
    SimpleGraph.reachable_eq_reflTransGen
  refine ⟨c.supp, forestComponent hr c, ?_⟩
  exact (forestAcyclic (G := c.toSimpleGraph)
    (A := A.submatrix (Subtype.val : c.supp → V) Subtype.val) (fun _ _ => Iff.rfl)).mpr
      ht.isAcyclic

lemma forestPullback {V W : Type} {A : SgM V} {B : SgM W} {s : Set W}
    {w : W} (hs : s = {j | Relation.ReflTransGen (fun i j => B i j ≠ 0) w j})
    (ht : sgAcyclic (B.submatrix (Subtype.val : s → W) Subtype.val))
    (f : V → W) (x : V) (hf : f x = w) (hi : Function.Injective f)
    (he : ∀ i j, A i j ≠ 0 → B (f i) (f j) ≠ 0) : sgTreeComp A := by
  let t := {j | Relation.ReflTransGen (fun i j => A i j ≠ 0) x j}
  have hmem (y : t) : f y ∈ s := by
    rw [hs, ← hf]
    exact Relation.ReflTransGen.lift (p := fun i j => B i j ≠ 0) f he x y y.prop
  let g : t → s := fun y => ⟨f y, hmem y⟩
  have hg : Function.Injective g := fun _ _ e =>
    Subtype.ext (hi (congrArg Subtype.val e))
  refine ⟨t, ⟨x, rfl⟩, ?_⟩
  intro n v hc
  apply ht n (g ∘ v)
  refine ⟨hc.1, congrArg g hc.2.1, ?_, fun i hi' => he _ _ (hc.2.2.2 i hi')⟩
  exact fun _ ha _ hb e => hc.2.2.1 ha hb (hg e)

lemma forestSparseVertex {V : Type} [Fintype V] {A : SgM V} (h : sgGraph A)
    (hsmall : sgSize A < Fintype.card V) :
    ∃ u, ∀ y z, A u y ≠ 0 → A u z ≠ 0 → y = z := by
  have hsum : ∑ u, sgDeg A u < ∑ _ : V, (2 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, card_univ]
    exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hsmall
  obtain ⟨u, _, hu⟩ := Finset.exists_lt_of_sum_lt hsum
  refine ⟨u, ?_⟩
  intro y z hy hz
  by_contra hne
  have hs : ({y,z} : Finset V) ⊆ (forestGraph h).neighborFinset u := by
    intro i hi
    rw [mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hy
    · exact hz
  have hcard := Finset.card_le_card hs
  rw [card_pair hne, card_neighborFinset_eq_degree] at hcard
  rw [forestDegree h] at hu
  exact (not_le_of_gt hu) (by exact_mod_cast hcard)

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
  [∀ i, DecidableEq (X i)] {P : ∀ i, SgM (X i)}

lemma forestCPEntry (P : ∀ i, SgM (X i)) (u v : ∀ i, X i) (i : I) (hi : u i ≠ v i) :
    sgCP P u v = if ∀ j, j ≠ i → u j = v j then P i (u i) (v i) else 0 := by
  unfold sgCP
  rw [Matrix.of_apply]
  exact Finset.sum_eq_single_of_mem i (mem_univ _) (fun j _ hji =>
    ite_eq_right (fun he => hi (he i hji.symm)))

lemma forestCPGraph (h : ∀ i, sgGraph (P i)) : sgGraph (sgCP P) := by
  have hd (u : ∀ i, X i) : sgCP P u u = 0 := by
    simp [sgCP, fun i => (h i).1]
  refine ⟨hd, ?_, ?_⟩
  · intro u v
    simp only [sgCP, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    have he : (∀ j, j ≠ i → u j = v j) ↔ (∀ j, j ≠ i → v j = u j) :=
      ⟨fun e j hj => (e j hj).symm, fun e j hj => (e j hj).symm⟩
    simp only [he, (h i).2.1 (u i) (v i)]
  · intro u v
    by_cases e : u = v
    · exact Or.inl (e ▸ hd v)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp e
    rw [forestCPEntry P u v i hi]
    split
    · exact (h i).2.2 _ _
    · exact Or.inl rfl

lemma forestUpdate (h : ∀ i, sgGraph (P i)) (u : ∀ i, X i) (i : I) (x y : X i) :
    sgCP P (Function.update u i x) (Function.update u i y) = P i x y := by
  by_cases e : x = y
  · subst y
    rw [(forestCPGraph h).1, (h i).1]
  rw [forestCPEntry P _ _ i (by simpa), ite_eq_left ?_, Function.update_self, Function.update_self]
  intro j hj
  simp [Function.update_of_ne hj]

-- Restricting a tree component along any one coordinate gives a tree
-- component in that factor. A vertex of degree at most one locates the
-- only possible factor without an isolated vertex.
-- [REPAIR] The paragraph before Theorem 3.11 concerns a nonempty family
-- of signed graphs. An empty vertex set in any factor makes m < n impossible.
-- An isolated vertex counts as a tree. Thus when every factor has one,
-- any factor can serve as the designated exception. Only necessity is claimed.
theorem prove_claim_64 : Audit.A3591.claim_64 := by
  intro I _ hne _ X _ _ _ P h G hsmall
  have hG : sgGraph G := forestCPGraph h
  have ht := forestTreeComponent hG hsmall
  refine ⟨ht, ?_⟩
  obtain ⟨s, ⟨w, hs⟩, ha⟩ := ht
  have hf (i : I) : sgTreeComp (P i) := by
    refine forestPullback hs ha (Function.update w i) (w i)
      (Function.update_eq_self i w) (Function.update_injective w i) ?_
    intro x y he
    change sgCP P _ _ ≠ 0
    rwa [forestUpdate h]
  obtain ⟨u, hu⟩ := forestSparseVertex hG hsmall
  have he (i : I) (x : X i) (hx : P i (u i) x ≠ 0) : G u (Function.update u i x) ≠ 0 := by
    have eq := forestUpdate h u i (u i) x
    rw [Function.update_eq_self] at eq
    exact fun e => hx (eq.symm.trans e)
  by_cases hall : ∀ i, ∀ x, P i (u i) x = 0
  · obtain ⟨i⟩ := hne
    exact ⟨i, hf i, fun j _ => ⟨u j, hall j⟩⟩
  push Not at hall
  obtain ⟨i, x, hx⟩ := hall
  refine ⟨i, hf i, ?_⟩
  intro j hji
  refine ⟨u j, ?_⟩
  intro y
  by_contra hy
  have eq := congrFun (hu _ _ (he i x hx) (he j y hy)) j
  rw [Function.update_of_ne hji, Function.update_self] at eq
  exact hy (by rw [← eq, (h j).1])

end Sub.S11337
