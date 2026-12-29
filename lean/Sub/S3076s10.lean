import Mathlib
import Audit.A3076
import Audit.A3076s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3076s10

open Audit.A3076 SimpleGraph Finset
open Audit.A3076s10 (IsForest oneS tAB QGens)
universe u

-- Each nonempty induced subgraph of a forest has fewer edges than vertices.
theorem forest_forward {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ha : G.IsAcyclic) :
    IsForest (inducedEdges G univ) := by
  classical
  constructor
  · intro s hs
    obtain ⟨x, -, y, -, hxy, rfl⟩ := (mem_filter.mp hs).2
    simp [hxy.ne]
  intro S hS
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hS
  letI : Nonempty (↥(S : Set V)) := ⟨⟨x,hx⟩⟩
  let H := G.induce (S : Set V)
  have hH : H.edgeSet.ncard + 1 ≤ S.card := by
    simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using
      (ha.induce (S : Set V)).ncard_edgeSet_add_one_le_card
  let f : Sym2 (↥(S : Set V)) → Finset V :=
    fun z => (z.map Subtype.val).toFinset
  suffices h : (↑((inducedEdges G univ).filter (fun e => e ⊆ S)) : Set (Finset V)) ⊆
      f '' H.edgeSet from by
    rw [← Set.ncard_coe_finset]
    exact lt_of_le_of_lt ((Set.ncard_le_ncard h).trans Set.ncard_image_le) hH
  intro e he
  obtain ⟨he,heS⟩ := mem_filter.mp he
  obtain ⟨a,-,b,-,hab,rfl⟩ := (mem_filter.mp he).2
  let c : ↥(S : Set V) := ⟨a, heS (by simp)⟩
  let d : ↥(S : Set V) := ⟨b, heS (by simp)⟩
  exact ⟨s(c,d), (show H.Adj c d from hab), by unfold f; rw [Sym2.map_mk, Sym2.toFinset_mk_eq]⟩

-- A cycle violates that strict inequality on its support. Its edge multiset
-- has no duplicates, so mapping edges to unordered pairs preserves the count.
theorem forest_reverse {X : Type} [Fintype X] [DecidableEq X]
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph X) (e : X ≃ V) (E : Finset (Finset V)) (he : IsForest E)
    (hedge : ∀ x y, G.Adj x y → ({e x,e y} : Finset V) ∈ E) : G.IsAcyclic := by
  classical
  by_contra h
  obtain ⟨u, p, hp⟩ := not_isAcyclic_iff_exists_isCycle.mp h
  have ht : u ∈ p.support.tail := by
    have hn := hp.ne_nil
    cases p with
    | nil => contradiction
    | cons hx q => exact q.end_mem_support
  let S := p.support.tail.toFinset.map e.toEmbedding
  have hS : S ≠ ∅ := nonempty_iff_ne_empty.mp ⟨e u, mem_map.mpr ⟨_, List.mem_toFinset.mpr ht,rfl⟩⟩
  have ms {x : X} (hx : x ∈ p.support) : e x ∈ S := by
    refine mem_map.mpr ⟨x,List.mem_toFinset.mpr ?_,rfl⟩
    rcases p.mem_support_iff.mp hx with rfl | h
    · exact ht
    · exact h
  let f : Sym2 X → Finset V := fun z => (z.map e).toFinset
  have inj : Function.Injective f := by
    intro a b h
    apply Sym2.map.injective e.injective
    exact Sym2.ext fun x => by rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset]; change x ∈ f a ↔ x ∈ f b; rw [h]
  have hle : p.edges.toFinset.card ≤ (E.filter fun a => a ⊆ S).card := by
    refine Finset.card_le_card_of_injOn f ?_ inj.injOn
    intro z hz
    induction z using Sym2.inductionOn with
    | _ x y =>
      have hxy := List.mem_toFinset.mp hz
      apply mem_filter.mpr
      simp only [f, Sym2.map_mk, Sym2.toFinset_mk_eq]
      refine ⟨hedge _ _ (p.adj_of_mem_edges hxy), ?_⟩
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact ms (Walk.mem_support_of_mem_edges hxy (by simp))
      · obtain rfl := mem_singleton.mp ht
        exact ms (Walk.mem_support_of_mem_edges hxy (by simp))
  have hh := lt_of_le_of_lt hle (he.2 S hS)
  simp only [S, card_map, List.toFinset_card_of_nodup hp.edges_nodup,
    List.toFinset_card_of_nodup hp.support_nodup, p.length_edges, List.length_tail,
    p.length_support] at hh
  omega

variable {X : Type} [Fintype X] [DecidableEq X] {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph X) [DecidableRel G.Adj] (e : X ≃ V) (E : Finset (Finset V))

theorem transported_edges (two : ∀ a ∈ E, a.card = 2)
    (adj : ∀ x y, G.Adj x y ↔ ({e x,e y} : Finset V) ∈ E) :
    (inducedEdges G univ).map e.finsetCongr.toEmbedding = E := by
  ext a
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := mem_map.mp h
    obtain ⟨x,-,y,-,hxy,rfl⟩ := (mem_filter.mp hb).2
    simpa [Equiv.finsetCongr_apply] using (adj x y).mp hxy
  · intro h
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (two a h)
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    refine mem_map.mpr ⟨{i,j},mem_filter.mpr ⟨mem_univ _,i,mem_univ _,j,mem_univ _,
      (adj i j).mpr h,rfl⟩,?_⟩
    simp [Equiv.finsetCongr_apply]

theorem transported_degree (two : ∀ a ∈ E, a.card = 2)
    (adj : ∀ x y, G.Adj x y ↔ ({e x,e y} : Finset V) ∈ E) (x : X) :
    inducedDeg G univ x = (E.filter fun A => e x ∈ A).card := by
  apply card_bij (fun y _ => {e x,e y})
  · intro y hy
    exact mem_filter.mpr ⟨(adj x y).mp (mem_filter.mp hy).2,by simp⟩
  · intro y hy z hz h
    have hmem : e y ∈ ({e x,e z} : Finset V) := h ▸ (show e y ∈ ({e x,e y} : Finset V) by simp)
    rcases mem_insert.mp hmem with h1|h2
    · exact False.elim ((mem_filter.mp hy).2.ne (e.injective h1.symm))
    · exact e.injective (mem_singleton.mp h2)
  · intro a ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    obtain ⟨v,w,_,rfl⟩ := card_eq_two.mp (two a ha)
    rcases mem_insert.mp hx with rfl|hw
    · obtain ⟨j,rfl⟩ := e.surjective w
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,(adj x j).mpr ha⟩,rfl⟩
    · obtain rfl := mem_singleton.mp hw
      obtain ⟨j,rfl⟩ := e.surjective v
      rw [pair_comm] at ha
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,(adj x j).mpr ha⟩,pair_comm _ _⟩

theorem transported_basis (A S : Finset X) :
    oneS (e.finsetCongr A) (e.finsetCongr S) = ind A S := by
  simp [oneS, ind]

theorem transported_t (A B S : Finset X) :
    tAB (e.finsetCongr A) (e.finsetCongr B) (e.finsetCongr S) = tVec A B S := by
  have hu : e.finsetCongr (A ∪ B) = e.finsetCongr A ∪ e.finsetCongr B := map_union A B
  have hi : e.finsetCongr (A ∩ B) = e.finsetCongr A ∩ e.finsetCongr B := map_inter A B
  simp only [tAB,tVec,← hu,← hi, Pi.add_apply,Pi.sub_apply,transported_basis]

-- Relabelling preserves every coordinate of h, including the degree term.
theorem transported_h (two : ∀ a ∈ E, a.card = 2)
    (adj : ∀ x y, G.Adj x y ↔ ({e x,e y} : Finset V) ∈ E) (S : Finset X) :
    Audit.A3076s10.hH E (e.finsetCongr S) = hH G univ S := by
  have hu : e.finsetCongr univ = univ := by ext v; simp [Equiv.finsetCongr_apply,mem_map_equiv]
  have hs (x : X) : e.finsetCongr {x} = {e x} := map_singleton _ _
  have hE : (∑ A ∈ E, oneS A (e.finsetCongr S)) = ∑ A ∈ inducedEdges G univ, ind A S := by
    rw [← transported_edges G e E two adj, sum_map]
    exact sum_congr rfl fun A _ => transported_basis e A S
  simp only [Audit.A3076s10.hH,hH,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,
    Finset.sum_apply,Pi.smul_apply,hE]
  congr 2
  · rw [← hu,transported_basis]
  · symm
    apply Fintype.sum_equiv e
    intro x
    simp only [transported_degree G e E two adj,← hs x,transported_basis]

-- Index all pair and singleton generators by one disjoint union.
theorem transport_cone {w : Finset X → ℝ} {z : Finset V → ℝ}
    (h : inQV w) (he : ∀ S : Finset X, z (e.finsetCongr S) = w S) :
    Audit.A3076s10.inQV z := by
  classical
  obtain ⟨c,α,β,hα,hβ,hw⟩ := h
  let I := (Finset X × Finset X) ⊕ Finset X
  let a : I → ℝ := Sum.elim (fun p => α p.1 p.2) β
  let b : I → Finset V → ℝ := Sum.elim
    (fun p => tAB (e.finsetCongr p.1) (e.finsetCongr p.2))
    (fun A => oneS (e.finsetCongr A))
  let g := (Fintype.equivFin I).symm
  have ha : ∀ i, 0 ≤ a i := by
    rintro (⟨A,B⟩|A)
    · exact hα A B
    · exact hβ A
  have hb : ∀ i, b i ∈ QGens := by
    rintro (⟨A,B⟩|A)
    · exact Or.inl ⟨(e.finsetCongr A,e.finsetCongr B), rfl⟩
    · exact Or.inr ⟨e.finsetCongr A,rfl⟩
  refine ⟨_,fun i => a (g i),fun i => b (g i),c,fun i => ha _,fun i => hb _,?_⟩
  rw [g.sum_comp (fun i => a i • b i)]
  change z - _ = ∑ i : ((Finset X × Finset X) ⊕ Finset X), a i • b i
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  ext T
  obtain ⟨S,rfl⟩ := e.finsetCongr.surjective T
  have hz : oneS ∅ (e.finsetCongr S) = ind ∅ S := by
    simpa [Equiv.finsetCongr_apply] using transported_basis e ∅ S
  simp only [Pi.sub_apply,he,hw,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,hz,a,b,
    Sum.elim_inl,Sum.elim_inr,transported_t,transported_basis]
  abel

theorem q_add {w z : Finset X → ℝ} (h : inQV w) (h' : inQV z) : inQV (w + z) := by
  obtain ⟨c,a,b,ha,hb,rfl⟩ := h
  obtain ⟨d,r,s,hr,hs,rfl⟩ := h'
  refine ⟨c+d,fun A B => a A B + r A B,fun A => b A + s A,
    fun A B => add_nonneg (ha _ _) (hr _ _),fun A => add_nonneg (hb _) (hs _),?_⟩
  simp only [add_smul,sum_add_distrib]
  abel

theorem q_free (c : ℝ) : inQV (c • ind (∅ : Finset X)) := by
  exact ⟨c,fun _ _ => 0,fun _ => 0, fun _ _ => le_rfl, fun _ => le_rfl,by simp⟩

theorem q_gen (a : ℝ) (ha : 0 ≤ a) (w : Finset X → ℝ) (hw : w ∈ QGens) :
    inQV (a • w) := by
  rcases hw with ⟨⟨A,B⟩,rfl⟩|⟨A,rfl⟩
  · refine ⟨0,fun C D => if C = A then (if D = B then a else 0) else 0,
      fun _ => 0,fun C D => ?_,fun _ => le_rfl,?_⟩
    · dsimp only
      split_ifs <;> first | exact ha | exact le_rfl
    · simp only [zero_smul,sum_const_zero,zero_add,add_zero]
      rw [sum_eq_single A]
      · rw [sum_eq_single B]
        · simp only [if_true]
          rfl
        · intro C _ hC
          simp [hC]
        · simp
      · intro D _ hD
        simp [hD]
      · simp
  · refine ⟨0,fun _ _ => 0,fun C => if C = A then a else 0,fun _ _ => le_rfl,
      fun C => ?_,?_⟩
    · dsimp only
      split_ifs <;> first | exact ha | exact le_rfl
    · simp [ite_smul]
      rfl

-- Pull each summand back separately. Only the empty-set coefficient is free.
theorem cone_pull {w : Finset X → ℝ} {z : Finset V → ℝ}
    (h : Audit.A3076s10.inQV z) (he : ∀ S : Finset X, z (e.finsetCongr S) = w S) :
    inQV w := by
  obtain ⟨n,a,b,c,ha,hb,heq⟩ := h
  let k := fun i (S : Finset X) => b i (e.finsetCongr S)
  have hk (i : Fin n) : k i ∈ QGens := by
    rcases hb i with ⟨⟨A,B⟩,hi⟩ | ⟨A,hi⟩
    · obtain ⟨C,rfl⟩ := e.finsetCongr.surjective A
      obtain ⟨D,rfl⟩ := e.finsetCongr.surjective B
      change tAB _ _ = b i at hi
      refine Or.inl ⟨(C,D),?_⟩
      ext S
      unfold k
      rw [← hi,transported_t]
      rfl
    · obtain ⟨C,rfl⟩ := e.finsetCongr.surjective A
      change oneS _ = b i at hi
      refine Or.inr ⟨C,?_⟩
      ext S
      unfold k
      rw [← hi,transported_basis]
      rfl
  have q (s : Finset (Fin n)) : inQV (∑ i ∈ s, a i • k i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (q_free (X := X) 0)
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact q_add (q_gen _ (ha i) _ (hk i)) ih
  have hw : w = (∑ i, a i • k i) + c • ind ∅ := by
    ext S
    have hz : oneS ∅ (e.finsetCongr S) = ind ∅ S := by
      simpa [Equiv.finsetCongr_apply] using transported_basis e ∅ S
    rw [← he, sub_eq_iff_eq_add.mp heq]
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,k,hz]
  rw [hw]
  exact q_add (q _) (q_free _)

theorem forest_map (D : Finset (Finset X)) (hd : IsForest D) :
    IsForest (D.map e.finsetCongr.toEmbedding) := by
  constructor
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    exact (card_map ..).trans (hd.1 _ hb)
  · intro T ht
    obtain ⟨S,rfl⟩ := e.finsetCongr.surjective T
    rw [filter_map,card_map,Equiv.finsetCongr_apply,card_map]
    have hs : S ≠ ∅ := by intro h; apply ht; simp [h,Equiv.finsetCongr_apply]
    have h : (D.filter ((fun t => t ⊆ S.map e.toEmbedding) ∘ e.finsetCongr.toEmbedding)) =
        D.filter (fun t => t ⊆ S) := by
      apply filter_congr
      exact fun t _ => map_subset_map
    rw [h]
    exact hd.2 S hs

theorem adj_of_edges (x y : X) :
    G.Adj x y ↔ ({e x,e y} : Finset V) ∈ (inducedEdges G univ).map e.finsetCongr.toEmbedding := by
  have eq : e.finsetCongr {x,y} = {e x,e y} := by simp [Equiv.finsetCongr_apply]
  rw [← eq,mem_map_equiv,Equiv.symm_apply_apply]
  constructor
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,x,mem_univ _,y,mem_univ _,h,rfl⟩
  · intro h
    obtain ⟨a,_,b,_,hab,hxy⟩ := (mem_filter.mp h).2
    have ha : a ∈ ({x,y} : Finset X) := by rw [hxy]; simp
    have hb : b ∈ ({x,y} : Finset X) := by rw [hxy]; simp
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact (hab.ne rfl).elim
    · exact hab
    · exact hab.symm
    · exact (hab.ne rfl).elim

-- A finite enumeration handles arbitrary vertex types. In the other
-- direction use ULift so the second statement keeps its universe.
theorem solution : Audit.A3076.claim_10 ↔ Audit.A3076s10.claim_1.{u} := by
  classical
  constructor
  · intro h V inst de E he
    letI : Fintype V := inst
    letI : DecidableEq V := de
    let X := Fin (Fintype.card V)
    let e : X ≃ V := (Fintype.equivFin V).symm
    let G : SimpleGraph X := {
      Adj := fun x y => ({e x,e y} : Finset V) ∈ E
      symm := ⟨by intro x y hxy; rw [pair_comm]; exact hxy⟩
      loopless := ⟨by
        intro x hx
        have hc := he.1 _ hx
        simp at hc⟩ }
    have ha : ∀ x y, G.Adj x y ↔ ({e x,e y} : Finset V) ∈ E := fun _ _ => Iff.rfl
    have hg := forest_reverse G e E he (fun x y => (ha x y).mp)
    have hw := h X G hg
    apply transport_cone e hw
    intro S
    simp only [Pi.neg_apply, transported_h G e E he.1 ha]
  · intro h X inst de G adj hg
    let e : X ≃ ULift.{u} X := Equiv.ulift.symm
    let E := (inducedEdges G univ).map e.finsetCongr.toEmbedding
    have he : IsForest E := forest_map e _ (forest_forward G hg)
    have hw := h _ inferInstance inferInstance E he
    apply cone_pull e hw
    intro S
    simp only [Pi.neg_apply, transported_h G e E he.1 (adj_of_edges G e)]

end Sub.S3076s10
