import Mathlib
import Audit.A8297

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10381

open Finset SimpleGraph Audit.A8297
open scoped Classical

variable {n : ℕ} {T H : Graph n}

-- [REPAIR] Boundary convention at L135 and L1378: give the lone vertex of the one-vertex tree weight zero, the empty maximum in the naturals. This includes that tree with its unique centroid.
-- L1259 and L1375 use determination up to isomorphism. The root and the outer endpoint of each labelled edge give the explicit vertex matching below. A representative can equally be found by finite search over trees on n vertices, with n given by the number of edge labels plus one.
-- Orient every edge away from the unique centroid.
abbrev E15 (T : Graph n) := ↥T.edgeSet
structure Root15 (T : Graph n) : Prop where
  tree : T.IsTree
  ctr : centered T

noncomputable def root15 (h : Root15 T) : Vtx n := h.ctr.exists.choose
noncomputable def side15 (h : Root15 T) (a : E15 T) := far T a.val (root15 h)
noncomputable def rank15 (h : Root15 T) (a : E15 T) := (side15 h a).card

theorem shore15 (h : Root15 T) (a : E15 T) : Shore T a.val (side15 h a) :=
  chooseShore h.tree a.property _

theorem rootOut15 (h : Root15 T) (a : E15 T) : root15 h ∉ side15 h a := by
  simp [side15,far]

noncomputable def tip15 (h : Root15 T) (a : E15 T) : Vtx n :=
  (shore15 h a).ends.choose

theorem tipEnds15 (h : Root15 T) (a : E15 T) :
    ∃ y, a.val = s(tip15 h a,y) ∧ tip15 h a ∈ side15 h a ∧ y ∉ side15 h a :=
  (shore15 h a).ends.choose_spec

theorem tipIn15 (h : Root15 T) (a : E15 T) : tip15 h a ∈ side15 h a := by
  obtain ⟨_,_,p,_⟩ := tipEnds15 h a
  exact p

theorem short15 (h : Root15 T) (a : E15 T) :
    0 < rank15 h a ∧ 2 * rank15 h a < n := by
  refine ⟨card_pos.mpr (shore15 h a).ne,?_⟩
  have hc : root15 h ∈ centroids T := h.ctr.exists.choose_spec
  have bound := (centerTest h.tree _).mp hc
  have l : rank15 h a ≤ weight T (root15 h) := branchLe a.property _
  by_contra! bad
  have he := halfEnds h.tree (shore15 h a) (show 2*rank15 h a=n by omega)
  obtain ⟨x,y,e,p,q⟩ := (shore15 h a).ends
  have u : x ∈ centroids T := by rw [he,e];simp
  have v : y ∈ centroids T := by rw [he,e];simp
  exact q ((h.ctr.unique u v) ▸ p)

theorem split15 (h : Root15 T) (a : E15 T) : splitSize T a.val (rank15 h a) := by
  have k := short15 h a
  exact ⟨k.1,k.2.le,(sizeOne (shore15 h a)).trans (Multiset.pair_comm _ _)⟩

theorem sideEq15 (h : Root15 T) {a : E15 T} {L : Finset (Vtx n)}
    (s : Shore T a.val L) (l : 2 * L.card < n) : side15 h a=L := by
  apply s.out
  intro m
  have p : side15 h a=Lᶜ := s.inside m
  have k := (short15 h a).2
  rw [rank15,p,card_compl,Fintype.card_fin] at k
  omega

-- The endpoint of edge a lies below b exactly when its side is inside that of b.
theorem nested15 (h : Root15 T) {a b : E15 T} (ne : a≠b)
    (p : tip15 h a ∈ side15 h b) :
    side15 h a ⊆ side15 h b ∧ rank15 h a < rank15 h b := by
  obtain ⟨y,e,z,q⟩ := tipEnds15 h a
  have d : (T.deleteEdges {b.val}).Adj (tip15 h a) y :=
    deleteEdges_adj.mpr ⟨T.mem_edgeSet.mp (e ▸ a.property),fun u =>
      ne (Subtype.ext (e.trans (show s(tip15 h a,y)=b.val from u)))⟩
  have t := (((shore15 h b).same _ _).mp d.reachable).mp p
  have out : avoids (side15 h b)ᶜ a.val := by
    intro v hv
    rw [e] at hv
    rcases Sym2.mem_iff.mp hv with rfl|rfl <;> simp [p,t]
  have ss := ((shore15 h a).flip.nesting (shore15 h b).flip out).resolve_right
    (fun g => disjoint_left.mp g (mem_compl.mpr (rootOut15 h b)) (mem_compl.mpr (rootOut15 h a)))
  have sub : side15 h a ⊆ side15 h b := by
    intro v hv
    by_contra m
    exact (mem_compl.mp (ss (mem_compl.mpr m))) hv
  exact ⟨sub,card_lt_card ⟨sub,fun u => q (u t)⟩⟩

theorem insidePair15 (h : Root15 T) (a b : E15 T) :
    tip15 h a ∈ side15 h b ↔ a=b ∨
      rank15 h a < rank15 h b ∧ n-rank15 h b ∈ cuts T {b.val,a.val} := by
  by_cases eq : a=b
  · subst a; simp [tipIn15]
  rw [or_iff_right eq]
  by_cases le : rank15 h a < rank15 h b
  · rw [and_iff_right le]
    obtain ⟨L,R,q⟩ := forks h.tree b.property a.property (fun w => eq (Subtype.ext w.symm))
    have left := short15 h b
    have right := short15 h a
    rcases orderedCuts h.tree q (split15 h b) (split15 h a) le.le with
      ⟨i,j,e⟩ | ⟨_,i,j,e⟩
    · have t : side15 h a=R := sideEq15 h q.right (by omega)
      have u : side15 h b=L := sideEq15 h q.left (by omega)
      have ne : tip15 h a ∉ side15 h b := by
        rw [u]
        exact fun p => disjoint_left.mp q.sep p (t ▸ tipIn15 h a)
      rw [e,iff_false_left ne]
      simp
      omega
    have t : side15 h a=R := sideEq15 h q.right (by omega)
    have u : side15 h b=Lᶜ := sideEq15 h q.left.flip (by rw [card_compl,Fintype.card_fin];omega)
    rw [e,u]
    have v : tip15 h a ∈ R := t ▸ tipIn15 h a
    exact iff_of_true (mem_compl.mpr (fun m => disjoint_left.mp q.sep m v)) (by simp)
  exact iff_of_false (fun p => le (nested15 h eq p).2) (fun p => le p.1)

theorem edgeCard15 (h : Root15 T) : Fintype.card (E15 T)+1=n := by
  rw [show Fintype.card (E15 T) = T.edgeFinset.card from T.card_edgeSet]
  simpa using h.tree.card_edgeFinset

noncomputable def node15 (h : Root15 T) : Option (E15 T) → Vtx n
  | none => root15 h
  | some a => tip15 h a

theorem nodeBij15 (h : Root15 T) : Function.Bijective (node15 h) := by
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_option,Fintype.card_fin]
  refine ⟨?_,edgeCard15 h⟩
  rintro (_|a) (_|b) e
  · rfl
  · exact (rootOut15 h b ((show root15 h=tip15 h b from e).symm ▸ tipIn15 h b)).elim
  · exact (rootOut15 h a ((show tip15 h a=root15 h from e) ▸ tipIn15 h a)).elim
  change tip15 h a=tip15 h b at e
  by_cases ne : a=b
  · rw [ne]
  have t := (nested15 h ne (e.symm ▸ tipIn15 h b)).2
  exact (not_lt_of_ge t.le (nested15 h (Ne.symm ne) (e ▸ tipIn15 h a)).2).elim

noncomputable def vertex15 (h : Root15 T) : Option (E15 T) ≃ Vtx n :=
  Equiv.ofBijective _ (nodeBij15 h)

noncomputable def match15 (h : Root15 T) (k : Root15 H) (p : E15 T ≃ E15 H) :
    Vtx n ≃ Vtx n :=
  (vertex15 h).symm.trans ((Equiv.optionCongr p).trans (vertex15 k))

theorem matchNode15 (h : Root15 T) (k : Root15 H) (p : E15 T ≃ E15 H)
    (a : Option (E15 T)) :
    match15 h k p (node15 h a) = node15 k (Option.map p a) := by
  change match15 h k p (vertex15 h a)=_
  rw [match15,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem preserves15 (h : Root15 T) (k : Root15 H) (p : E15 T ≃ E15 H)
    (one : ∀ a, cuts T {a.val}=cuts H {(p a).val}) (pair : samePairs T H p)
    (a : E15 T) (x : Vtx n) :
    x ∈ side15 h a ↔ match15 h k p x ∈ side15 k (p a) := by
  have ranks (b : E15 T) : rank15 h b = rank15 k (p b) := by
    have l := short15 h b
    have r := short15 k (p b)
    have t := equalParts (((split15 h b).2.2.symm.trans (one b)).trans (split15 k (p b)).2.2)
    omega
  obtain ⟨s,rfl⟩ := (nodeBij15 h).2 x
  rw [matchNode15]
  cases s with
  | none => exact iff_of_false (rootOut15 h a) (rootOut15 k (p a))
  | some b =>
    change tip15 h b ∈ side15 h a ↔ tip15 k (p b) ∈ side15 k (p a)
    by_cases e : a=b
    · subst a; simp [tipIn15]
    rw [insidePair15,insidePair15,ranks,ranks,pair _ _ e,p.injective.eq_iff]


-- Different vertices are adjacent iff just one of the cuts separates them.
theorem crossing15 (h : Root15 T) (x y : Vtx n) :
    T.Adj x y ↔ x ≠ y ∧ ∃ a : E15 T, ∀ b : E15 T, a≠b →
      (x ∈ side15 h b ↔ y ∈ side15 h b) := by
  constructor
  · intro e
    refine ⟨e.ne, ⟨s(x,y),T.mem_edgeSet.mpr e⟩, ?_⟩
    intro b ne
    have t : (T.deleteEdges {b.val}).Adj x y :=
      deleteEdges_adj.mpr ⟨e,fun z => ne (Subtype.ext z)⟩
    exact ((shore15 h b).same x y).mp t.reachable
  rintro ⟨ne,a,k⟩
  obtain ⟨p,hp⟩ := h.tree.connected.exists_isPath x y
  have sub : p.edges.toFinset ⊆ {a.val} := by
    intro e he
    have q := List.mem_toFinset.mp he
    let b : E15 T := ⟨e,p.edges_subset_edgeSet q⟩
    rw [mem_singleton]
    by_contra neq
    have g := ((shore15 h b).same x y).mpr (k b fun w => neq (congrArg Subtype.val w.symm))
    exact (pathCut h.tree p hp e).mp g q
  have le := card_le_card sub
  rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,Walk.length_edges,card_singleton] at le
  have p0 := (Walk.length_eq_zero_iff (p:=p)).not.mpr (p.not_nil_of_ne ne)
  exact p.adj_of_length_eq_one (by omega)

theorem prove_claim_15 : Audit.A8297.claim_15 := by
  intro n T H t u c d p one pair
  let h : Root15 T := ⟨t,c⟩
  let k : Root15 H := ⟨u,d⟩
  let f := match15 h k p
  have g := preserves15 h k p one pair
  refine ⟨⟨f,?_⟩⟩
  intro x y
  rw [crossing15 h,crossing15 k,f.injective.ne_iff]
  apply and_congr_right'
  constructor
  · rintro ⟨a,e⟩
    obtain ⟨a,rfl⟩ := p.surjective a
    refine ⟨a,?_⟩
    intro b ne
    exact (g b x).trans ((e (p b) (p.injective.ne ne)).trans (g b y).symm)
  rintro ⟨a,e⟩
  refine ⟨p a,?_⟩
  intro b ne
  obtain ⟨b,rfl⟩ := p.surjective b
  exact (g b x).symm.trans ((e b (fun u => ne (congrArg p u))).trans (g b y))


-- The small side below an edge contains at least one terminal edge.
theorem proper16 (h : Root15 T) (a : E15 T) (l : 1 < rank15 h a) :
    ∃ b : E15 T, b≠a ∧ tip15 h b ∈ side15 h a := by
  obtain ⟨v,hv,ne⟩ := exists_mem_ne (show 1 < (side15 h a).card from l) (tip15 h a)
  obtain ⟨s,rfl⟩ := (nodeBij15 h).2 v
  cases s with
  | none => exact (rootOut15 h a hv).elim
  | some b => exact ⟨b,fun p => ne (congrArg (tip15 h) p),hv⟩

theorem terminal16 (h : Root15 T) (a : E15 T) :
    ∃ b : E15 T, rank15 h b=1 ∧ tip15 h b ∈ side15 h a := by
  generalize e : rank15 h a=m
  induction m using Nat.strong_induction_on generalizing a with
  | ind m ih =>
    by_cases one : rank15 h a=1
    · exact ⟨a,one,tipIn15 h a⟩
    have p := (short15 h a).1
    obtain ⟨b,ne,q⟩ := proper16 h a (by omega)
    have u := nested15 h ne q
    obtain ⟨c,r,z⟩ := ih _ (show rank15 h b < m by rw [← e];exact u.2) b rfl
    exact ⟨c,r,u.1 z⟩

theorem equalRanks16 (h : Root15 T) {a b : E15 T} {x : Vtx n}
    (u : x ∈ side15 h a) (v : x ∈ side15 h b) (e : rank15 h a=rank15 h b) : a=b := by
  by_contra ne
  obtain ⟨L,R,q⟩ := forks h.tree a.property b.property (fun w => ne (Subtype.ext w))
  rcases orderedCuts h.tree q (split15 h a) (split15 h b) e.ge with
    ⟨i,j,_⟩ | ⟨lt,_,_,_⟩
  · have l := short15 h a
    rw [sideEq15 h q.left (by omega)] at u
    rw [sideEq15 h q.right (by omega)] at v
    exact disjoint_left.mp q.sep u v
  omega

theorem twoTips16 (h : Root15 T) {a b : E15 T} (ne : a ≠ b)
    (i : rank15 h a=1) (j : rank15 h b=1) : n-2 ∈ cuts T {a.val,b.val} := by
  have x := split15 h a
  have y := split15 h b
  rw [i] at x
  rw [j] at y
  rw [(prove_claim_12 n T h.tree a.val a.property b.val b.property
    (fun w => ne (Subtype.ext w)) 1 1 x y le_rfl).1 rfl]
  simp

-- To handle even the case of two leaves, assign to each edge a terminal
-- descendant and its own side size. Equal size sides are disjoint.
theorem extra16 (h : Root15 T) (hn : 5 ≤ n) (a z : E15 T) (ne : a≠z)
    (u : rank15 h a=1) :
    ∃ b : E15 T, b≠a ∧ b≠z ∧ n-2 ∈ cuts T {a.val,b.val} := by
  by_contra! no
  choose f hf using terminal16 h
  let code := fun x => (f x,rank15 h x)
  let target := ({a,z} : Finset (E15 T)) ×ˢ Icc 1 ((n-1)/2)
  have emb : Function.Injective code := by
    intro b c eq
    have eqf : f b=f c := congrArg Prod.fst eq
    have m := (hf b).2
    rw [eqf] at m
    exact equalRanks16 h m (hf c).2 (congrArg Prod.snd eq)
  have sub : univ.image code ⊆ target := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    have s := short15 h x
    refine mem_product.mpr ⟨?_,mem_Icc.mpr (show 1 ≤ rank15 h x ∧ rank15 h x ≤ (n-1)/2 by omega)⟩
    change f x ∈ ({a,z} : Finset (E15 T))
    by_contra bad
    simp only [mem_insert,mem_singleton,not_or] at bad
    exact no _ bad.1 bad.2 (twoTips16 h (Ne.symm bad.1) u (hf x).1)
  have all : univ.image code = target := by
    refine eq_of_subset_of_card_le sub ?_
    have w := edgeCard15 h
    rw [card_image_of_injective _ emb,card_univ]
    unfold target
    rw [card_product,Nat.card_Icc,card_insert_of_notMem (by simpa using ne),card_singleton]
    omega
  have use (b : E15 T) (hb : b=a ∨ b=z) (k : ℕ) (k1 : 1 ≤ k) (k2 : k ≤ 2) :
      ∃ x, f x=b ∧ rank15 h x=k := by
    have v : (b,k) ∈ univ.image code := by
      rw [all]
      exact mem_product.mpr ⟨by simpa using hb,mem_Icc.mpr ⟨k1,by omega⟩⟩
    obtain ⟨x,_,hx⟩ := mem_image.mp v
    exact ⟨x,congrArg Prod.fst hx,congrArg Prod.snd hx⟩
  obtain ⟨x,fx,_⟩ := use z (Or.inr rfl) 1 le_rfl (by decide)
  have rz : rank15 h z=1 := fx ▸ (hf x).1
  obtain ⟨y,fy,ry⟩ := use a (Or.inl rfl) 2 (by decide) le_rfl
  have y1 : y≠a := by intro e;rw [e,u] at ry;omega
  have y2 : y≠z := by intro e;rw [e,rz] at ry;omega
  apply no y y1 y2
  have m : tip15 h a ∈ side15 h y := fy ▸ (hf y).2
  have p := ((insidePair15 h a y).mp m).resolve_left (Ne.symm y1)
  rw [Finset.pair_comm,← ry]
  exact p.2


-- For an edge with small side size i bigger than one, the largest part
-- in its row of the cut data has size n-i. It occurs precisely when
-- the second cut lies in the small side.
theorem bounds16 (h : Root15 T) {a b : E15 T} (ne : a≠b) {m : ℕ}
    (w : m ∈ cuts T {a.val,b.val}) :
    m ≤ n-rank15 h a ∧
      (m=n-rank15 h a → tip15 h b ∈ side15 h a) := by
  obtain ⟨L,R,q⟩ := forks h.tree a.property b.property (fun e => ne (Subtype.ext e))
  have p := equalParts ((sizeOne q.left).symm.trans (split15 h a).2.2)
  have t := q.room
  have r := card_pos.mpr q.right.ne
  have l := short15 h a
  rw [twoSizes h.tree q] at w
  simp at w
  refine ⟨by omega,?_⟩
  intro e
  have z : side15 h a=Lᶜ := sideEq15 h q.left.flip (by rw [card_compl,Fintype.card_fin];omega)
  have s : side15 h b=R := sideEq15 h q.right (by omega)
  rw [z]
  exact mem_compl.mpr (fun u => disjoint_left.mp q.sep u (s ▸ tipIn15 h b))

theorem tipInj16 (h : Root15 T) : Function.Injective (tip15 h) :=
  fun a b eq => Option.some.inj (show some a = some b from (nodeBij15 h).1 eq)

theorem extremal16 (h : Root15 T) {a b z : E15 T}
    (hb : b≠a) (hz : z≠a) (u : tip15 h z ∈ side15 h a)
    (l : 1 < rank15 h a) (w : n-2 ∈ cuts T {a.val,b.val}) : b=z := by
  have p := bounds16 h hb.symm w
  have r := short15 h a
  have v := p.2 (by omega)
  have le : ((side15 h a).erase (tip15 h a)).card ≤ 1 := by
    rw [card_erase_of_mem (tipIn15 h a)]
    change rank15 h a-1 ≤ 1
    omega
  exact tipInj16 h (card_le_one.mp le _ (mem_erase.mpr ⟨(tipInj16 h).ne hb,v⟩)
    _ (mem_erase.mpr ⟨(tipInj16 h).ne hz,u⟩))

theorem rankLe16 (h : Root15 T) (k : Root15 H) (p : E15 T ≃ E15 H)
    (pair : samePairs T H p) (a : E15 T) : rank15 k (p a) ≤ rank15 h a := by
  by_cases l : 1 < rank15 h a
  · obtain ⟨b,ne,hb⟩ := proper16 h a l
    have m := (((insidePair15 h b a).mp hb).resolve_left ne).2
    rw [pair _ _ ne.symm] at m
    have q := (bounds16 k (p.injective.ne ne.symm) m).1
    have t := short15 k (p a)
    omega
  by_contra! lt
  have s := short15 h a
  have t := short15 k (p a)
  obtain ⟨z,ne,hz⟩ := proper16 k (p a) (by omega)
  obtain ⟨z,rfl⟩ := p.surjective z
  have nz : a≠z := fun e => ne (congrArg p e.symm)
  obtain ⟨b,hb,u,w⟩ := extra16 h (by omega) a z nz (by omega)
  rw [pair _ _ hb.symm] at w
  exact u (p.injective (extremal16 k (p.injective.ne hb) ne hz (by omega) w))

theorem prove_claim_16 : Audit.A8297.claim_16 := by
  intro n T H t u c d p pair
  let h : Root15 T := ⟨t,c⟩
  let k : Root15 H := ⟨u,d⟩
  have back : samePairs H T p.symm := by
    intro a b ne
    simpa using (pair (p.symm a) (p.symm b) (p.symm.injective.ne ne)).symm
  apply prove_claim_15 n T H t u c d p _ pair
  intro a
  have e := rankLe16 k h p.symm back (p a)
  rw [p.symm_apply_apply] at e
  rw [(split15 h a).2.2,(split15 k (p a)).2.2,le_antisymm e (rankLe16 h k p pair a)]

end Sub.S10381
