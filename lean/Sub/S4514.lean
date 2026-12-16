import Audit.A4292
import Audit.A4292s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4514

open Audit.A4292s28
open Audit.A4292.Friedman0405020LateReadback (inclusionCount LabelInclusion inclusionExt38 inclusionExists38 PruningState pruneOutgoing isPruningStep noLeaves fullyPruned validPruningState prunedGraph tangleCountBound expectedTangleCount probabilityContains uniformOf)
open Audit.A4292.Friedman0405020TangleReadback (PairedGraph TaggedGraph Sig inverseSig taggedPermutationGraph permutationGraph)
open Relation Finset Filter
open scoped Classical Topology
variable {s v e n d : ℕ} {X Y A B : Type}

abbrev Mask (s : ℕ) (X : Type) := Fin s → X → X → Prop

def edge (G : TaggedGraph s X A) (a : A) (u : Sig s) (x y : X) :=
  G.tag a = u ∧ G.source a = x ∧ G.source (G.opposite a) = y

def links (G : TaggedGraph s X A) (u : Sig s) (x y : X) := ∃ a, edge G a u x y

def patternOf (G : TaggedGraph s X A) : Mask s X := fun i => links G (i,false)

def Thin (G : TaggedGraph s X A) :=
  ∀ a b, G.tag a = G.tag b → G.source a = G.source b →
    G.source (G.opposite a) = G.source (G.opposite b) → a = b

theorem flip_edge {G : TaggedGraph s X A} {a : A} {u : Sig s} {x y : X} (h : edge G a u x y) :
    edge G (G.opposite a) (inverseSig u) y x := by
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨G.tag_opposite a,rfl,congrArg G.source (G.opposite_involutive a)⟩

theorem flip_links (G : TaggedGraph s X A) (i : Fin s) (x y : X) :
    links G (i,true) x y ↔ patternOf G i y x := by
  constructor <;> rintro ⟨a,h⟩ <;> exact ⟨_,flip_edge h⟩

theorem perm_pattern (g : Fin s → Equiv.Perm (Fin n)) (i : Fin s) (x y : Fin n) :
    patternOf (taggedPermutationGraph g) i x y ↔ g i x = y := by
  constructor
  · rintro ⟨⟨⟨j,z⟩,b⟩,ht,hs,hd⟩
    change (j,b) = (i,false) at ht
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
    change z = x at hs
    subst x;exact hd
  · intro h
    exact ⟨((i,x),false),rfl,rfl,h⟩

theorem perm_thin (g : Fin s → Equiv.Perm (Fin n)) : Thin (taggedPermutationGraph g) := by
  rintro ⟨⟨i,x⟩,b⟩ ⟨⟨j,y⟩,c⟩ e hx hy
  change (i,b) = (j,c) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  cases b
  · change x = y at hx;rw [hx]
  · change x = y at hy;rw [hy]

variable {G : TaggedGraph s X A} {H : TaggedGraph s Y B}

theorem inc_target (f : LabelInclusion G H) (a : A) :
    f.vertices (G.source (G.opposite a)) = H.source (H.opposite (f.arcs a)) := by
  rw [f.source_comm,f.opposite_comm]

theorem inc_thin (f : LabelInclusion G H) (h : Thin H) : Thin G := by
  intro a b he hu hv
  apply f.arcs.injective
  apply h
  · rw [←f.label_comm,←f.label_comm,he]
  · rw [←f.source_comm,←f.source_comm,hu]
  · rw [←inc_target,←inc_target,hv]

def carries (P : Mask s X) (Q : Mask s Y) (g : X ↪ Y) :=
  ∀ i x y, P i x y → Q i (g x) (g y)

theorem inc_preserves (f : LabelInclusion G H) : carries (patternOf G) (patternOf H) f.vertices := by
  rintro i _ _ ⟨a,ht,rfl,rfl⟩
  exact ⟨f.arcs a,(f.label_comm a).symm.trans ht,(f.source_comm a).symm,(inc_target f a).symm⟩

theorem carry_both (g : X ↪ Y) (h : carries (patternOf G) (patternOf H) g)
    (u : Sig s) (x y : X) (e : links G u x y) : links H u (g x) (g y) := by
  rcases u with ⟨i,_|_⟩
  · exact h _ _ _ e
  · exact (flip_links _ _ _ _).mpr (h _ _ _ ((flip_links _ _ _ _).mp e))

theorem from_vertex (hg : Thin G) (hh : Thin H) (g : X ↪ Y)
    (h : carries (patternOf G) (patternOf H) g) :
    ∃ f : LabelInclusion G H, f.vertices = g := by
  choose F e using (show ∀ a, links H (G.tag a) (g (G.source a)) (g (G.source (G.opposite a)))
    from fun a => carry_both g h _ _ _ ⟨a,rfl,rfl,rfl⟩)
  have inject : Function.Injective F := by
    intro a b eq
    apply hg
    · rw [←(e a).1,←(e b).1,eq]
    · apply g.injective
      rw [←(e a).2.1,←(e b).2.1,eq]
    · apply g.injective
      rw [←(e a).2.2,←(e b).2.2,eq]
  refine ⟨⟨g,⟨F,inject⟩,fun a => (e a).2.1.symm,?_,fun a => (e a).1.symm⟩,rfl⟩
  intro a
  change F (G.opposite a) = H.opposite (F a)
  apply hh
  · rw [(e _).1,G.tag_opposite,H.tag_opposite,(e a).1]
  · rw [(e _).2.1,(e a).2.2]
  · rw [(e _).2.2,H.opposite_involutive,G.opposite_involutive,(e a).2.1]

theorem vertex_only (hh : Thin H) : Function.Injective (fun f : LabelInclusion G H => f.vertices) := by
  intro f g h
  change f.vertices = g.vertices at h
  refine inclusionExt38 (fun _ => by rw [h]) (fun a => hh _ _ ?_ ?_ ?_)
  · rw [←f.label_comm,←g.label_comm]
  · rw [←f.source_comm,←g.source_comm,h]
  · rw [←inc_target,←inc_target,h]

theorem label_count (hg : Thin G) (hh : Thin H) :
    inclusionCount G H = Nat.card {g : X ↪ Y // carries (patternOf G) (patternOf H) g} := by
  let j (f : LabelInclusion G H) : {g : X ↪ Y // carries (patternOf G) (patternOf H) g} :=
    ⟨f.vertices,inc_preserves f⟩
  apply Nat.card_congr (Equiv.ofBijective j ?_)
  refine ⟨fun f g e => vertex_only hh (congrArg Subtype.val e),?_⟩
  rintro ⟨u,hu⟩
  obtain ⟨f,hf⟩ := from_vertex hg hh u hu
  exact ⟨f,Subtype.ext hf⟩

def Represents (T : Pattern v d) (F : TaggedGraph (d/2) (Fin v) A) :=
  Thin F ∧ T = patternOf F

variable {T : Pattern v d} {F : TaggedGraph (d/2) (Fin v) A}

theorem fit_iff (h : Represents T F) (g : PermSample n d) (f : Fin v ↪ Fin n) :
    fits T g f ↔ carries (patternOf F) (patternOf (taggedPermutationGraph g)) f := by
  rw [h.2]
  unfold fits carries
  simp only [perm_pattern]

theorem copy_eq (h : Represents T F) (g : PermSample n d) :
    copies T g = inclusionCount F (taggedPermutationGraph g) := by
  rw [label_count h.1 (perm_thin g)]
  unfold copies
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fit_iff h g))

theorem includes_iff (h : Represents T F) (g : PermSample n d) :
    F.includes (taggedPermutationGraph g) ↔ ∃ f, fits T g f := by
  rw [inclusionExists38]
  constructor
  · rintro ⟨a⟩
    exact ⟨_,(fit_iff h g a.vertices).mpr (inc_preserves a)⟩
  · rintro ⟨u,hu⟩
    obtain ⟨f,_⟩ := from_vertex h.1 (perm_thin g) u ((fit_iff h g u).mp hu)
    exact ⟨f⟩

theorem expected_eq {e : ℕ} {F : TaggedGraph (d/2) (Fin v) (Fin e)} (h : Represents T F) :
    meanCount T = expectedTangleCount F := by
  funext n
  unfold meanCount expectedTangleCount
  simp only [copy_eq h]

theorem hit_eq {e : ℕ} {F : TaggedGraph (d/2) (Fin v) (Fin e)} (h : Represents T F) :
    hitProb T = probabilityContains F := by
  funext n
  have hit (g : PermSample n d) : 0 < copies T g ↔ F.includes (taggedPermutationGraph g) := by
    rw [includes_iff h g,copies,Nat.card_pos_iff]
    exact ⟨fun a => a.1.elim fun x => ⟨x.val,x.property⟩,
      fun ⟨x,hx⟩ => ⟨⟨⟨x,hx⟩⟩,inferInstance⟩⟩
  unfold probabilityContains uniformOf hitProb
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,filter_true,card_univ,hit]

theorem adj_match (h : Represents T F) (x y) :
    (∃ i, T i x y ∨ T i y x) ↔ F.toPairedGraph.adjacent x y := by
  rw [h.2]
  constructor
  · rintro ⟨i,⟨a,_,hx,hy⟩|⟨a,_,hy,hx⟩⟩
    · exact ⟨a,hx,hy⟩
    · exact ⟨F.opposite a,hx,(congrArg F.source (F.opposite_involutive a)).trans hy⟩
  · rintro ⟨a,rfl,rfl⟩
    cases ha : F.tag a with
    | mk i b =>
      have t : edge F a (i,b) (F.source a) (F.source (F.opposite a)) := ⟨ha,rfl,rfl⟩
      cases b
      · exact ⟨i,.inl ⟨a,t⟩⟩
      · exact ⟨i,.inr ⟨_,flip_edge t⟩⟩

theorem tangle_equiv (h : Represents T F) : tangle T ↔ F.isPermutationTangle := by
  let R := fun x y => ∃ i, T i x y ∨ T i y x
  have e : R = F.toPairedGraph.adjacent := funext fun x => funext fun y => propext (adj_match h x y)
  constructor
  · rintro ⟨hv,hc,n,g,f,hf⟩
    have a : ∀ x y, ReflTransGen R x y := hc
    rw [e] at a
    have hn : 0 < n := Nat.zero_le _ |>.trans_lt (f ⟨0,hv⟩).isLt
    exact ⟨⟨⟨0,hv⟩,a _⟩,n,g,hn,(includes_iff h g).mpr ⟨f,hf⟩⟩
  · rintro ⟨⟨x,hx⟩,n,g,_,hg⟩
    refine ⟨(Nat.zero_le _).trans_lt x.isLt,?_,n,g,(includes_iff h g).mp hg⟩
    change ∀ x y, ReflTransGen R x y
    have hy (y) : ReflTransGen R x y := by rw [e];exact hx y
    intro u w
    have rev (v) (q : ReflTransGen R x v) : ReflTransGen R v x := by
      induction q with
      | refl => exact .refl
      | tail _ hi ih =>
        obtain ⟨i,hh⟩ := hi
        exact .head ⟨i,hh.symm⟩ ih
    exact (rev u (hy u)).trans (hy w)

abbrev WordsOf (T : Pattern v d) :=
  {p : Fin (d/2) × Fin v × Fin v // T p.1 p.2.1 p.2.2}

abbrev Signed (T : Pattern v d) := WordsOf T × Bool

def unsigned (T : Pattern v d) (o : Signed T) := o.1.val.1

def endpt (T : Pattern v d) (o : Signed T) :=
  if o.2 then o.1.val.2.2 else o.1.val.2.1

def swapSign (T : Pattern v d) (o : Signed T) : Signed T := (o.1,!o.2)

theorem swap_twice (o : Signed T) : swapSign T (swapSign T o) = o := by
  simp [swapSign]

def drawNet (T : Pattern v d) (c : A ≃ Signed T) : TaggedGraph (d/2) (Fin v) A where
  source a := endpt T (c a)
  opposite a := c.symm (swapSign T (c a))
  opposite_involutive a := by simp [swap_twice]
  tag a := (unsigned T (c a),(c a).2)
  tag_opposite a := by simp [inverseSig,unsigned,swapSign]

theorem draw_rep (T : Pattern v d) (c : A ≃ Signed T) : Represents T (drawNet T c) := by
  constructor
  · intro a b ht hs he
    apply c.injective
    simp only [drawNet,Equiv.apply_symm_apply] at ht hs he
    generalize c a = x, c b = y at *
    rcases x with ⟨⟨⟨i,u,v⟩,p⟩,l⟩
    rcases y with ⟨⟨⟨j,w,z⟩,q⟩,k⟩
    simp only [unsigned,Prod.mk.injEq] at ht
    obtain ⟨rfl,rfl⟩ := ht
    cases l <;> simp [endpt,swapSign] at hs he <;> subst_vars <;> rfl
  · funext i x y
    apply propext
    constructor
    · intro h
      let a : Signed T := (⟨(i,x,y),h⟩,false)
      refine ⟨c.symm a,?_⟩
      simp [edge,drawNet,a,unsigned,endpt,swapSign]
    · rintro ⟨a,ht,hx,hy⟩
      simp only [drawNet,Equiv.apply_symm_apply] at ht hx hy
      generalize c a = q at *
      rcases q with ⟨⟨⟨j,u,w⟩,h⟩,b⟩
      simp only [unsigned,Prod.mk.injEq] at ht
      obtain ⟨rfl,rfl⟩ := ht
      simp [endpt,swapSign] at hx hy
      subst_vars;exact h

theorem arc_card (T : Pattern v d) : Nat.card (WordsOf T) = arcNum T := by
  unfold WordsOf arcNum
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]

def forwards (G : TaggedGraph s X A) (a : A) : A :=
  if (G.tag a).2 then G.opposite a else a

theorem forwards_tag (G : TaggedGraph s X A) (a : A) : (G.tag (forwards G a)).2 = false := by
  unfold forwards
  split
  · next e => simp [G.tag_opposite,inverseSig,e]
  · next e => simpa using e

theorem forwards_flip (G : TaggedGraph s X A) (a : A) :
    forwards G (G.opposite a) = forwards G a := by
  unfold forwards
  rw [G.tag_opposite,G.opposite_involutive]
  cases e : (G.tag a).2 <;> simp [e,inverseSig]

def posPair (G : TaggedGraph s X A) :
    Quotient G.toPairedGraph.edgePairSetoid ≃ {a // (G.tag a).2 = false} where
  toFun := Quotient.lift (fun a => ⟨forwards G a,forwards_tag G a⟩) (by
    intro a b hb
    rcases hb with rfl|rfl
    · rfl
    · exact Subtype.ext (forwards_flip G a).symm)
  invFun a := Quotient.mk _ a.val
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ a =>
      apply Quotient.sound
      change a = forwards G a ∨ a = G.opposite (forwards G a)
      unfold forwards
      split
      · exact .inr (G.opposite_involutive a).symm
      · exact .inl rfl
  right_inv a := by
    apply Subtype.ext
    change forwards G a.val = a.val
    simp [forwards,a.property]

theorem order_eq (h : Represents T F) :
    F.toPairedGraph.order = (arcNum T : ℤ) - v := by
  have eq : Nat.card {a // (F.tag a).2 = false} = Nat.card (WordsOf T) := by
    let P : {a // (F.tag a).2 = false} → WordsOf T := fun a =>
      ⟨((F.tag a.val).1,F.source a.val,F.source (F.opposite a.val)),by
        rw [h.2]
        exact ⟨a.val,Prod.ext rfl a.property,rfl,rfl⟩⟩
    refine Nat.card_congr (Equiv.ofBijective P ⟨?_,?_⟩)
    · rintro ⟨a,ha⟩ ⟨b,hb⟩ he
      have he' := congrArg Subtype.val he
      simp only [P,Prod.mk.injEq] at he'
      exact Subtype.ext (h.1 a b (Prod.ext he'.1 (ha.trans hb.symm)) he'.2.1 he'.2.2)
    · rintro ⟨⟨i,x,y⟩,hp⟩
      change T i x y at hp
      rw [h.2] at hp
      obtain ⟨a,ha,rfl,rfl⟩ := hp
      exact ⟨⟨a,by rw [ha]⟩,Subtype.ext (by simp [P,ha])⟩
  rw [PairedGraph.order,Nat.card_congr (posPair F),eq,arc_card,Nat.card_fin]

variable {K : TaggedGraph (d/2) (Fin v) (Fin e)}

noncomputable def clip (K : TaggedGraph (d/2) (Fin v) (Fin e)) (U : Set (Fin v)) :
    PruningState v e :=
  (U.toFinset,univ.filter fun a => K.source a ∈ U ∧ K.source (K.opposite a) ∈ U)

theorem clip_mem (K : TaggedGraph (d/2) (Fin v) (Fin e)) (U : Set (Fin v)) (a : Fin e) :
    a ∈ (clip (d:=d) K U).2 ↔ K.source a ∈ U ∧ K.source (K.opposite a) ∈ U := by
  simp [clip]

theorem clip_ok (K : TaggedGraph (d/2) (Fin v) (Fin e)) (U : Set (Fin v)) :
    validPruningState K.toPairedGraph (clip (d:=d) K U) := by
  intro a ha
  simp [clip] at ha ⊢
  rw [K.opposite_involutive a]
  exact ⟨ha.1,ha.2,ha.1⟩

def allowed (T : Pattern v d) (U : Set (Fin v)) (x : Fin v) (q : Fin (d/2) × Fin v × Bool) :=
  q.2.1 ∈ U ∧ (if q.2.2 then T q.1 q.2.1 x else T q.1 x q.2.1)

theorem allowed_card (T : Pattern v d) (U : Set (Fin v)) (x : Fin v) :
    Nat.card {q // allowed T U x q} = liveDeg T U x := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,Fintype.sum_prod_type]
  unfold liveDeg
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  rw [Fintype.sum_bool]
  by_cases hy : y ∈ U <;> simp [allowed,hy,add_comm]

theorem degree_eq (h : Represents T K) (U : Set (Fin v)) (x : Fin v) (hx : x ∈ U) :
    (pruneOutgoing K.toPairedGraph (clip (d:=d) K U) x).card = liveDeg T U x := by
  let C := pruneOutgoing K.toPairedGraph (clip (d:=d) K U) x
  have mem (a : Fin e) : a ∈ C ↔ K.source a = x ∧ K.source (K.opposite a) ∈ U := by
    simp only [C,pruneOutgoing,mem_filter,clip_mem]
    constructor
    · exact fun t => ⟨t.2,t.1.2⟩
    · exact fun t => ⟨⟨t.1.symm ▸ hx,t.2⟩,t.1⟩
  have link (i : Fin (d/2)) (y : Fin v) (b : Bool) :
      (if b then T i y x else T i x y) ↔ links K (i,b) x y := by
    rw [h.2]
    cases b
    · rfl
    · exact (flip_links K i x y).symm
  let f : C → {q // allowed T U x q} := fun a =>
    ⟨((K.tag a.val).1,K.source (K.opposite a.val),(K.tag a.val).2),
      (mem _ |>.mp a.property).2,(link _ _ _).mpr ⟨a.val,rfl,(mem _ |>.mp a.property).1,rfl⟩⟩
  rw [←allowed_card,←Fintype.card_coe,←Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro a b e
    have z := congrArg Subtype.val e
    simp only [f,Prod.mk.injEq] at z
    exact Subtype.ext (h.1 _ _ (Prod.ext z.1 z.2.2)
      (((mem _).mp a.property).1.trans ((mem _).mp b.property).1.symm) z.2.1)
  · rintro ⟨⟨i,y,b⟩,hy,z⟩
    obtain ⟨a,ha,hs,he⟩ := (link i y b).mp z
    exact ⟨⟨a,(mem _).mpr ⟨hs,he.symm ▸ hy⟩⟩,
      Subtype.ext (by simp [f,ha,he])⟩

theorem clip_initial (K : TaggedGraph (d/2) (Fin v) (Fin e)) :
    clip (d:=d) K Set.univ = (univ,univ) := by simp [clip]

theorem clip_erase (K : TaggedGraph (d/2) (Fin v) (Fin e)) {U : Set (Fin v)} (x : Fin v)
    (a : Fin e) (h : pruneOutgoing K.toPairedGraph (clip (d:=d) K U) x = {a}) :
    clip (d:=d) K (U \ {x}) =
      ((clip (d:=d) K U).1.erase x,((clip (d:=d) K U).2.erase a).erase (K.opposite a)) := by
  have key (b : Fin e) :
      b ∈ (clip (d:=d) K U).2 ∧ K.source b = x ↔ b = a := by
    rw [←mem_filter (p:=fun i => K.source i = x),show ((clip (d:=d) K U).2.filter fun i => K.source i = x) = {a} from h,
      mem_singleton]
  have ha := (key a).mpr rfl
  have flip (b) : K.opposite b ∈ (clip (d:=d) K U).2 ↔ b ∈ (clip (d:=d) K U).2 := by
    rw [clip_mem,clip_mem,K.opposite_involutive b,and_comm]
  apply Prod.ext
  · ext y
    simp [clip,and_comm]
  · ext b
    simp only [clip_mem,Set.mem_sdiff,Set.mem_singleton_iff,mem_erase]
    constructor
    · rintro ⟨⟨hu,hx⟩,hv,hy⟩
      refine ⟨?_,?_,hu,hv⟩
      · rintro rfl
        exact hy ((congrArg K.source (K.opposite_involutive a)).trans ha.2)
      · rintro rfl;exact hx ha.2
    · rintro ⟨hne,hn,hu,hv⟩
      have hb := (clip_mem (d:=d) K U b).mpr ⟨hu,hv⟩
      refine ⟨⟨hu,fun h' => hn ((key b).mp ⟨hb,h'⟩)⟩,hv,?_⟩
      intro e
      have e' := (key (K.opposite b)).mp ⟨(flip b).mpr hb,e⟩
      exact hne ((K.opposite_involutive b).symm.trans (congrArg K.opposite e'))

theorem clip_step (h : Represents T K) {U : Set (Fin v)} {Q : PruningState v e} :
    isPruningStep K.toPairedGraph (clip (d:=d) K U) Q ↔
      ∃ W, peel T U W ∧ Q = clip (d:=d) K W := by
  constructor
  · rintro ⟨x,hx,a,ha,rfl⟩
    have hu : x ∈ U := by simpa [clip] using hx
    exact ⟨_,⟨x,hu,(degree_eq h U x hu).symm.trans (card_eq_one.mpr ⟨a,ha⟩),rfl⟩,
      (clip_erase (d:=d) K x a ha).symm⟩
  · rintro ⟨W,⟨x,hx,he,rfl⟩,rfl⟩
    obtain ⟨a,ha⟩ := card_eq_one.mp ((degree_eq h U x hx).trans he)
    exact ⟨x,by simpa [clip] using hx,a,ha,clip_erase (d:=d) K x a ha⟩

theorem no_leaves (h : Represents T K) (U : Set (Fin v)) :
    noLeaves K.toPairedGraph (clip (d:=d) K U) ↔ ∀ x ∈ U, liveDeg T U x ≠ 1 := by
  unfold noLeaves
  refine forall_congr' fun x => ?_
  have hx : x ∈ (clip (d:=d) K U).1 ↔ x ∈ U := by simp [clip]
  rw [hx]
  exact imp_congr_right fun hu => by rw [degree_eq h U x hu]

theorem clip_terminal (h : Represents T K) {P : PruningState v e} :
    fullyPruned K.toPairedGraph P ↔ ∃ U, terminal T U ∧ P = clip (d:=d) K U := by
  constructor
  · rintro ⟨hr,hl⟩
    have helper {Q : PruningState v e}
        (a : ReflTransGen (isPruningStep K.toPairedGraph) (univ,univ) Q) :
        ∃ U, ReflTransGen (peel T) Set.univ U ∧ Q = clip (d:=d) K U := by
      induction a with
      | refl => exact ⟨_,.refl,(clip_initial (d:=d) K).symm⟩
      | tail _ hs ih =>
        obtain ⟨U,hU,rfl⟩ := ih
        obtain ⟨W,hw,e⟩ := (clip_step h).mp hs
        exact ⟨W,hU.tail hw,e⟩
    obtain ⟨U,hU,rfl⟩ := helper hr
    exact ⟨U,⟨hU,(no_leaves h U).mp hl⟩,rfl⟩
  · rintro ⟨U,⟨hu,hl⟩,rfl⟩
    refine ⟨?_,(no_leaves h U).mpr hl⟩
    rw [←clip_initial (d:=d) K]
    exact ReflTransGen.lift (r:=peel T) (p:=isPruningStep K.toPairedGraph) (clip (d:=d) K)
      (fun U W h' => (clip_step h).mpr ⟨W,h',rfl⟩) _ _ hu

def symGroup (P : Mask s X) :=
  {p : Equiv.Perm X // ∀ i x y, P i x y ↔ P i (p x) (p y)}

theorem automorphisms (G : TaggedGraph s X A) [Finite X] [Finite A] (hg : Thin G) :
    Nat.card (symGroup (patternOf G)) = inclusionCount G G := by
  let perm (a : LabelInclusion G G) := Equiv.ofBijective a.vertices
    ⟨a.vertices.injective,Finite.surjective_of_injective a.vertices.injective⟩
  have both (a : LabelInclusion G G) (i x y) :
      patternOf G i x y ↔ patternOf G i (perm a x) (perm a y) := by
    let hv := Finite.surjective_of_injective a.vertices.injective
    let he := Finite.surjective_of_injective a.arcs.injective
    let f := Audit.A4292.Friedman0405020LateReadback.invertLabelInclusion38 a hv he
    have left := (Audit.A4292.Friedman0405020LateReadback.invertLabelEquations38 a hv he).1
    refine ⟨inc_preserves a i x y,?_⟩
    intro h
    have p := inc_preserves f i (a.vertices x) (a.vertices y) h
    change patternOf G i (f.vertices (a.vertices x)) (f.vertices (a.vertices y)) at p
    rw [show f.vertices (a.vertices x) = x from left x,
      show f.vertices (a.vertices y) = y from left y] at p
    exact p
  let j : LabelInclusion G G → symGroup (patternOf G) := fun a => ⟨perm a,both a⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective j ?_)
  constructor
  · intro a b eq
    apply vertex_only hg
    exact Function.Embedding.ext fun v => congrArg (fun t : symGroup (patternOf G) => t.val v) eq
  · rintro ⟨p,hp⟩
    obtain ⟨a,ha⟩ := from_vertex hg hg p.toEmbedding (fun i x y => (hp i x y).mp)
    refine ⟨a,Subtype.ext (Equiv.Perm.ext fun v => ?_)⟩
    exact DFunLike.congr_fun ha v

theorem sym_reindex {P : Mask s X} {Q : Mask s Y} (f : X ≃ Y)
    (key : ∀ i x y, P i x y ↔ Q i (f x) (f y)) :
    Nat.card (symGroup P) = Nat.card (symGroup Q) := by
  unfold symGroup
  refine Nat.card_congr (f.permCongr.subtypeEquiv ?_)
  intro p
  constructor
  · intro h i x y
    obtain ⟨a,rfl⟩ := f.surjective x
    obtain ⟨b,rfl⟩ := f.surjective y
    simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,←key]
    exact h _ _ _
  · intro h i x y
    have q := h i (f x) (f y)
    simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply,←key] using q

theorem clip_thin (h : Thin K) (U : Set (Fin v))
    (hp : validPruningState K.toPairedGraph (clip (d:=d) K U)) :
    Thin (prunedGraph K _ hp) := by
  intro a b e e1 e2
  exact Subtype.ext (h _ _ e (congrArg Subtype.val e1) (congrArg Subtype.val e2))

theorem clip_pattern (h : Represents T K) (U : Set (Fin v))
    (hp : validPruningState K.toPairedGraph (clip (d:=d) K U))
    (i : Fin (d/2)) (x y : (clip (d:=d) K U).1) :
    patternOf (prunedGraph K _ hp) i x y ↔ T i x.val y.val := by
  rw [h.2]
  constructor
  · rintro ⟨a,ht,hx,hy⟩
    exact ⟨a.val,ht,congrArg Subtype.val hx,congrArg Subtype.val hy⟩
  · rintro ⟨a,ht,hx,hy⟩
    have ha : a ∈ (clip (d:=d) K U).2 := by
      rw [clip_mem,hx,hy]
      exact ⟨by simpa [clip] using x.property,by simpa [clip] using y.property⟩
    exact ⟨⟨a,ha⟩,ht,Subtype.ext hx,Subtype.ext hy⟩

theorem auto_eq (h : Represents T K) (U : Set (Fin v))
    (hp : validPruningState K.toPairedGraph (clip (d:=d) K U)) :
    autoCount T U = inclusionCount (prunedGraph K _ hp) (prunedGraph K _ hp) := by
  let f : U ≃ (clip (d:=d) K U).1 := Equiv.subtypeEquivRight fun _ => by simp [clip]
  rw [←automorphisms _ (clip_thin (d:=d) h.1 U hp)]
  exact sym_reindex (P:=fun i (a b : U) => T i a.val b.val) f
    (fun i x y => (clip_pattern h U hp i (f x) (f y)).symm)

noncomputable def wider (d : ℕ) : Option (Fin (d/2)) ≃ Fin ((d+2)/2) :=
  Fintype.equivFinOfCardEq (by simp only [Fintype.card_option,Fintype.card_fin];omega)

noncomputable def addOne (T : Pattern v d) : Pattern v (d+2) := fun j =>
  match (wider d).symm j with
  | none => fun _ _ => False
  | some i => T i

theorem wide_some (T : Pattern v d) (i : Fin (d/2)) :
    addOne T (wider d (some i)) = T i := by simp [addOne]

theorem wide_none (T : Pattern v d) :
    addOne T (wider d none) = (fun _ _ => False) := by simp [addOne]

theorem wide_all (T : Pattern v d) (x y : Fin v) :
    (∃ i, addOne T i x y ∨ addOne T i y x) ↔ (∃ i, T i x y ∨ T i y x) := by
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨i,rfl⟩ := (wider d).surjective j
    cases i with
    | none => simp [wide_none] at h
    | some i => exact ⟨i,by simpa only [wide_some] using h⟩
  · rintro ⟨i,h⟩
    exact ⟨wider d (some i),by simpa only [wide_some] using h⟩

noncomputable def samples (n d : ℕ) : (Equiv.Perm (Fin n) × PermSample n d) ≃ PermSample n (d+2) where
  toFun p j := match (wider d).symm j with
    | none => p.1
    | some i => p.2 i
  invFun q := (q (wider d none),fun i => q (wider d (some i)))
  left_inv x := by simp
  right_inv q := by
    funext j
    obtain ⟨i,rfl⟩ := (wider d).surjective j
    cases i <;> simp

theorem wide_fit (T : Pattern v d) (p : Equiv.Perm (Fin n) × PermSample n d)
    (f : Fin v ↪ Fin n) : fits (addOne T) (samples n d p) f ↔ fits T p.2 f := by
  constructor
  · intro h i x y e
    have z := h (wider d (some i)) x y (by rw [wide_some];exact e)
    simpa [samples] using z
  · intro h j x y e
    obtain ⟨i,rfl⟩ := (wider d).surjective j
    cases i with
    | none => simp [wide_none] at e
    | some i =>
      rw [wide_some] at e
      simpa [samples] using h i x y e

theorem wide_tangle (T : Pattern v d) (h : tangle T) : tangle (addOne T) := by
  obtain ⟨hv,hc,n,g,f,e⟩ := h
  refine ⟨hv,?_,n,samples n d (1,g),f,(wide_fit T _ _).mpr e⟩
  exact fun a b => ReflTransGen.mono (fun i j => (wide_all T i j).mpr) _ _ (hc a b)

theorem wide_arcs (T : Pattern v d) : arcNum (addOne T) = arcNum T := by
  unfold arcNum
  rw [←(wider d).sum_comp,Fintype.sum_option]
  simp only [wide_some,wide_none,ite_false,sum_const_zero,zero_add]

theorem wide_degree (T : Pattern v d) (U : Set (Fin v)) (x : Fin v) :
    liveDeg (addOne T) U x = liveDeg T U x := by
  unfold liveDeg
  rw [←(wider d).sum_comp,Fintype.sum_option]
  simp only [wide_some,wide_none,ite_false,add_zero,ite_self,sum_const_zero,zero_add]

theorem wide_terminal (T : Pattern v d) (U : Set (Fin v)) (h : terminal T U) :
    terminal (addOne T) U := by
  have e : peel (addOne T) = peel T := by
    funext X Y
    simp only [peel,wide_degree]
  simpa only [terminal,e,wide_degree] using h

theorem wide_auto (T : Pattern v d) (U : Set (Fin v)) :
    autoCount (addOne T) U = autoCount T U := by
  unfold autoCount
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
  constructor
  · intro h i
    simpa only [wide_some] using h (wider d (some i))
  · intro h j
    obtain ⟨i,rfl⟩ := (wider d).surjective j
    cases i with
    | none => simp [wide_none]
    | some i => simpa only [wide_some] using h i

theorem wide_copies (T : Pattern v d) (p : Equiv.Perm (Fin n) × PermSample n d) :
    copies (addOne T) (samples n d p) = copies T p.2 :=
  Nat.card_congr (Equiv.subtypeEquivRight (wide_fit T p))

theorem wide_avg (d n : ℕ) (F : PermSample n (d+2) → ℝ) (f : PermSample n d → ℝ)
    (h : ∀ p, F (samples n d p) = f p.2) :
    (∑ g, F g) / (Fintype.card (PermSample n (d+2)):ℝ) =
      (∑ g, f g) / (Fintype.card (PermSample n d):ℝ) := by
  have hn : 0 < (Fintype.card (Equiv.Perm (Fin n)):ℝ) := by positivity
  rw [←(samples n d).sum_comp,←Fintype.card_congr (samples n d),Fintype.card_prod,
    Fintype.sum_prod_type]
  simp only [h,sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]
  exact mul_div_mul_left _ _ hn.ne'

theorem wide_means (T : Pattern v d) : meanCount (addOne T) = meanCount T := by
  funext m
  exact wide_avg d m _ _ (fun p => congrArg Nat.cast (wide_copies T p))

theorem wide_hits (T : Pattern v d) : hitProb (addOne T) = hitProb T := by
  funext m
  unfold hitProb
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,←sum_boole]
  apply wide_avg
  intro p
  rw [wide_copies]

def uniformEstimate (T : Pattern v d) (U : Set (Fin v)) :=
  let r := arcNum T - v
  let c := (autoCount T U : ℝ)
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop,
    |meanCount T m - 1/(m:ℝ)^r| ≤ C/(m:ℝ)^(r+1) ∧
    1/((m:ℝ)^r*c) - 1/(2*c^2*(m:ℝ)^(2*r)) - C/(m:ℝ)^(r+1) ≤ hitProb T m

theorem uniform_of_second (h : Audit.A4292s28.claim_1) (hd : 0 < d) (he : Even d)
    (T : Pattern v d) (ht : tangle T) (ha : v ≤ arcNum T)
    (U : Set (Fin v)) (hu : terminal T U) : uniformEstimate T U := by
  have key : uniformEstimate (addOne T) U :=
    h (d+2) (by omega) (he.add (by decide : Even (2:ℕ))) _ (addOne T)
      (wide_tangle T ht) (by rw [wide_arcs];exact ha) U (wide_terminal T U hu)
  simp only [uniformEstimate,wide_arcs,wide_auto,wide_means,wide_hits] at key
  exact key

theorem estimate_iff (h : Represents T K) (ha : v ≤ arcNum T) (U : Set (Fin v))
    (hp : validPruningState K.toPairedGraph (clip (d:=d) K U)) :
    uniformEstimate T U ↔
    tangleCountBound (expectedTangleCount K) (probabilityContains K) K.toPairedGraph.order
      (inclusionCount (prunedGraph K _ hp) (prunedGraph K _ hp)) := by
  unfold uniformEstimate tangleCountBound
  rw [←expected_eq h,←hit_eq h,order_eq h,←Int.natCast_sub ha,←auto_eq h U hp]
  let r := arcNum T - v
  simp only [zpow_natCast,mul_comm (↑(autoCount T U) : ℝ)]
  constructor
  · rintro ⟨C,hc,hf⟩
    obtain ⟨N,hn⟩ := eventually_atTop.1 hf
    refine ⟨C+1,C+1,by linarith,by linarith,N,?_⟩
    intro n _ hN
    obtain ⟨a,b⟩ := hn n hN
    have hl : C / (n:ℝ)^(r+1) ≤ (C+1) / (n:ℝ)^(r+1) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact ⟨a.trans hl,(sub_le_sub_left hl _).trans b⟩
  · rintro ⟨C,D,hc,hd,N,hf⟩
    refine ⟨C+D,by linarith,?_⟩
    filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hn'
    obtain ⟨a,b⟩ := hf n hn' hn
    have hl : C / (n:ℝ)^(r+1) ≤ (C+D) / (n:ℝ)^(r+1) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hm : D / (n:ℝ)^(r+1) ≤ (C+D) / (n:ℝ)^(r+1) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact ⟨a.trans hl,(sub_le_sub_left hm _).trans b⟩

def originalAt (s : ℕ) :=
  ∀ (v e : ℕ) (G : TaggedGraph s (Fin v) (Fin e)), 0 < s → G.isPermutationTangle →
    0 ≤ G.toPairedGraph.order → ∀ (P : PruningState v e) (hp : validPruningState G.toPairedGraph P),
      fullyPruned G.toPairedGraph P → let H := prunedGraph G P hp
      tangleCountBound (expectedTangleCount G) (probabilityContains G) G.toPairedGraph.order (inclusionCount H H)

theorem original_of_second (h : Audit.A4292s28.claim_1) (d : ℕ) (hd : 0 < d) (he : Even d) :
    originalAt (d/2) := by
  intro v e G _ ht ho P hp hf
  let T : Pattern v d := patternOf G
  obtain ⟨conn,n,p,hn,hp'⟩ := ht
  obtain ⟨f⟩ := inclusionExists38.mp hp'
  have rep : Represents T G := ⟨inc_thin f (perm_thin p),rfl⟩
  obtain ⟨U,hu,rfl⟩ := (clip_terminal rep).mp hf
  rw [order_eq rep] at ho
  have a : v ≤ arcNum T := by omega
  exact (estimate_iff rep a U hp).mp (uniform_of_second h hd he T ((tangle_equiv rep).mpr
    ⟨conn,n,p,hn,hp'⟩) a U hu)

theorem solution : Audit.A4292.claim_28 ↔ Audit.A4292s28.claim_1 := by
  constructor
  · intro h d hd _ v T ht ha U hu
    let c := (Finite.equivFin (Signed T)).symm
    let G := drawNet T c
    have rep := draw_rep T c
    have hp := clip_ok (d:=d) G U
    apply (estimate_iff rep ha U hp).mpr
    exact h _ _ _ G (by omega) ((tangle_equiv rep).mp ht) (by rw [order_eq rep];omega)
      _ hp ((clip_terminal rep).mpr ⟨U,hu,rfl⟩)
  · intro h s v e G hs
    have z := original_of_second h (2*s) (by omega) (even_two_mul s)
    rw [show 2*s/2=s by omega] at z
    exact z v e G hs

end Sub.S4514
