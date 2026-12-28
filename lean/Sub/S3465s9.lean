import Mathlib
import Audit.A3465
import Audit.A3465s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3465s9

open SimpleGraph Finset Audit.A3465 Audit.A3465s9
open scoped Classical

private theorem cycles {V : Type} (G : SimpleGraph V) (k : ℕ) :
    containsCycle G k ↔ IsCycleLength_1 G k := by
  by_cases hk : 3 ≤ k
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
    unfold containsCycle
    rw [← cycleGraph_isContained_iff hk]
    change _ ↔ 3 ≤ m+2 ∧ ∃ f : Fin (m+2) → V,
      Function.Injective f ∧ ∀ i : Fin (m+2), G.Adj (f i) (f (i+1))
    constructor
    · rintro ⟨f⟩
      refine ⟨hk, f.toHom, f.injective, fun i => f.toHom.map_rel' ?_⟩
      rw [cycleGraph_adj]
      exact Or.inr (add_sub_cancel_left i 1)
    · rintro ⟨_,f,inj,step⟩
      refine ⟨⟨f, ?_⟩, inj⟩
      intro i j h
      rw [cycleGraph_adj,sub_eq_iff_eq_add',sub_eq_iff_eq_add'] at h
      rcases h with rfl|rfl
      · exact (step _).symm
      · exact step _
  · constructor
    · rintro ⟨v,p,hp,rfl⟩
      exact False.elim (hk hp.three_le_length)
    · exact fun h => False.elim (hk h.1)

private theorem edges {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] :
    edgeCount_1 G = G.edgeFinset.card := by
  rw [edgeCount_1,edgeFinset_card,← Nat.card_eq_fintype_card]
  let f : {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2} → G.edgeSet :=
    fun p => ⟨s(p.val.1,p.val.2),p.property.2⟩
  apply Nat.card_congr (Equiv.ofBijective f _)
  constructor
  · rintro ⟨⟨a,b⟩,ha,hb⟩ ⟨⟨c,d⟩,hc,hd⟩ he
    have h : s(a,b) = s(c,d) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact (lt_asymm ha hc).elim
  · rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      have had : G.Adj a b := he
      rcases lt_or_gt_of_ne had.ne with h|h
      · exact ⟨⟨(a,b),h,had⟩, rfl⟩
      · exact ⟨⟨(b,a),h,had.symm⟩, Subtype.ext (Sym2.eq_swap)⟩

private theorem edgeSum {n : ℕ} {G F H : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    (d : Disjoint A B) (a : IsSubgraphOn_1 G F A) (b : IsSubgraphOn_1 G H B) :
    countInSubgraphs_1 F H = edgeCount_1 F + edgeCount_1 H := by
  change edgeCount_1 (F ⊔ H) = _
  rw [edges,edges,edges]
  refine Eq.trans (b := (F.edgeFinset ∪ H.edgeFinset).card) ?_ ?_
  · apply congrArg Finset.card
    ext z
    rw [mem_union, mem_edgeFinset, mem_edgeFinset,mem_edgeFinset,
      SimpleGraph.edgeSet_sup,Set.mem_union]
  apply card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro hx hy
    have p : F.Adj x y := mem_edgeFinset.mp hx
    have q : H.Adj x y := mem_edgeFinset.mp hy
    exact Finset.disjoint_left.mp d (a _ _ p).2.1 (b _ _ q).2.1

private theorem extendPart {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (F : SimpleGraph A) [DecidableRel F.Adj] (le : F ≤ G.induce (A : Set (Fin n))) :
    ∃ H : SimpleGraph (Fin n), IsSubgraphOn_1 G H A ∧
      edgeCount_1 H = F.edgeFinset.card ∧ (F.IsBipartite → IsBipartite_1 H) := by
  let i : A ↪ Fin n := Function.Embedding.subtype (· ∈ A)
  refine ⟨F.map i,?_,?_,?_⟩
  · intro x y h
    obtain ⟨u,v,adj,rfl,rfl⟩ := (map_adj i F x y).mp h
    exact ⟨le adj,u.property,v.property⟩
  · rw [edges,SimpleGraph.card_edgeFinset_map]
  · rintro ⟨col⟩
    let e := (Fintype.equivFinOfCardEq (show Fintype.card Bool = 2 by simp)).symm
    refine ⟨Function.extend i (fun a => e (col a)) (fun _ => false),?_⟩
    intro x y h
    obtain ⟨u,v,adj,rfl,rfl⟩ := (map_adj i F x y).mp h
    rw [i.injective.extend_apply,i.injective.extend_apply]
    exact e.injective.ne (col.valid adj)

private theorem pullPart {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (e : Fin n ≃ V) (G : SimpleGraph V) (A : Finset (Fin n))
    (F : SimpleGraph (Fin n)) (le : IsSubgraphOn_1 (G.comap e) F A) :
    ∃ H : SimpleGraph (A.map e.toEmbedding),
      H ≤ G.induce (A.map e.toEmbedding : Set V) ∧
      H.edgeFinset.card = edgeCount_1 F ∧ (IsBipartite_1 F → H.IsBipartite) := by
  let i := e.toEmbedding
  let X : Set V := ↑(A.map i)
  let B := F.map i
  have supp : B.support ⊆ X := by
    intro x hx
    obtain ⟨y,h⟩ := (B.mem_support).mp hx
    obtain ⟨u,v,adj,rfl,rfl⟩ := (map_adj i F x y).mp h
    exact mem_map.mpr ⟨u,(le _ _ adj).2.1,rfl⟩
  refine ⟨B.induce X,?_,?_,?_⟩
  · intro x y h
    obtain ⟨u,v,adj,hu,hv⟩ := (map_adj i F x.val y.val).mp (induce_adj.mp h)
    change G.Adj x.val y.val
    rw [← hu, ← hv]
    exact (le _ _ adj).1
  · refine Eq.trans (b := B.edgeFinset.card) ?_ ?_
    · convert card_edgeFinset_induce_of_support_subset supp using 2
      all_goals congr 1 <;> exact Subsingleton.elim _ _
    · unfold B
      rw [edges]
      convert SimpleGraph.card_edgeFinset_map i F using 2
      all_goals congr 1 <;> exact Subsingleton.elim _ _
  · rintro ⟨col,valid⟩
    let t := Fintype.equivFinOfCardEq (show Fintype.card Bool = 2 by simp)
    refine ⟨Coloring.mk (fun x => t (col (e.symm x.val))) ?_⟩
    intro x y h
    obtain ⟨u,v,adj,hu,hv⟩ := (map_adj i F x.val y.val).mp (induce_adj.mp h)
    rw [← hu, ← hv]
    simpa only [i,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using
      t.injective.ne (valid _ _ adj)

theorem solution : Audit.A3465.claim_9 ↔ Audit.A3465s9.claim_1 := by
  constructor
  · intro h δ α hd hi ha n ne G odd
    rw [← inv_pow] at hi ne
    have bound (m : ℕ) (o : Odd m) (c : containsCycle G m) :
        (m : ℝ) ≤ α * (n : ℝ) := by
      exact le_of_not_gt fun p => odd ⟨m,p,Nat.odd_iff.mp o,(cycles G m).mp c⟩
    obtain ⟨A,B,F,H,c,d,left,right,lf,lh,col,b,cap⟩ :=
      h δ α hd hi ha n ne (Fin n) G (Fintype.card_fin n) bound
    obtain ⟨F',a,fa,fc⟩ := extendPart G A F lf
    obtain ⟨H',z,hz,_⟩ := extendPart G B H lh
    refine ⟨A,B,F',H',c,Finset.disjoint_iff_inter_eq_empty.mp d,a,z,?_,?_,fc col,?_,?_⟩
    · simpa only [card_eq_zero] using left
    · simpa only [card_eq_zero] using right
    · rwa [hz]
    · rw [edgeSum d a z,fa,hz,Nat.cast_add,edges]
      exact sub_le_iff_le_add'.mp cap
  · intro h δ α hd hi ha n ne V inst dec G rel card bound
    rw [inv_pow] at hi ne
    let e : Fin n ≃ V := (Fintype.equivFinOfCardEq card).symm
    let T := G.comap e
    have odd : ¬ ∃ m : ℕ, α * (n : ℝ) < (m : ℝ) ∧ m % 2 = 1 ∧ IsCycleLength_1 T m := by
      rintro ⟨m,lt,o,hm,f,inj,step⟩
      exact lt.not_ge (bound m (Nat.odd_iff.mpr o)
        ((cycles G m).mpr ⟨hm,e ∘ f,e.injective.comp inj,fun i => step i⟩))
    obtain ⟨A,B,F,H,c,d,a,z,left,right,col,b,cap⟩ := h δ α hd hi ha n ne T odd
    have dis := Finset.disjoint_iff_inter_eq_empty.mpr d
    obtain ⟨F',lf,fa,fc⟩ := pullPart e G A F a
    obtain ⟨H',lh,hz,_⟩ := pullPart e G B H z
    refine ⟨A.map e.toEmbedding,B.map e.toEmbedding,F',H',?_,
      (Finset.disjoint_map _).mpr dis,?_,?_,lf,lh,fc col,?_,?_⟩
    · rw [← Finset.map_union,c]
      exact Finset.map_univ_of_surjective e.surjective
    · rw [card_map,← card_eq_zero,card_map]
      exact left
    · rw [card_map,← card_eq_zero,card_map]
      exact right
    · rw [hz,card_map]
      exact b
    · have ec : edgeCount_1 T = G.edgeFinset.card := by
        unfold T
        rw [edges]
        exact (SimpleGraph.Iso.comap e G).card_edgeFinset_eq
      rw [edgeSum dis a z, Nat.cast_add, ec] at cap
      rw [fa,hz]
      exact sub_le_iff_le_add'.mpr cap

end Sub.S3465s9
