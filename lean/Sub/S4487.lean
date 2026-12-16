import Audit.A4292
import Audit.A4292s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4487

open Audit.A4292s22
open Audit.A4292.Friedman0405020TangleReadback (PairedGraph)
open Audit.A4292.Friedman0405020LateReadback (DirectedVLG awayFromArc reduced nonbacktrackingStep graphAsVLG cycleWalk coversCycle degreeAtLeastTwo stronglyNonbacktracking)
open Relation
open scoped Classical
variable {V A : Type}

def paired (G : Net V A) : PairedGraph V A := ⟨G.tail,G.rev,G.back⟩

def network (G : PairedGraph V A) : Net V A := ⟨G.source,G.opposite,G.opposite_involutive⟩

def reaches (G : Net V A) := ∀ a b, ReflTransGen (nextArc G) a b
def two (G : Net V A) := ∀ v, ∃ a b, a ≠ b ∧ G.tail a = v ∧ G.tail b = v
def statement (G : Net V A) :=
  (oneLoopy G ↔ reaches G) ∧ (reaches G ↔ ¬isRing G ∧ two G)

theorem connected_eq (G : Net V A) : (paired G).connected ↔ connectedN G := by
  have e (x y) : (paired G).adjacent x y ↔ ∃ a, True ∧ G.tail a = x ∧ head G a = y := by
    simp [paired,PairedGraph.adjacent,PairedGraph.target,head]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨⟨x⟩,fun i j => ?_⟩
    have rev {i j} (h : (paired G).adjacent i j) : (paired G).adjacent j i := by
      obtain ⟨a,rfl,rfl⟩ := h
      exact ⟨G.rev a,rfl,congrArg G.tail (G.back a)⟩
    have path {y} (h : ReflTransGen (paired G).adjacent x y) :
        ReflTransGen (paired G).adjacent y x := by
      induction h with
      | refl => exact .refl
      | tail _ hi ih => exact .head (rev hi) ih
    exact ReflTransGen.mono (fun x y => (e x y).mp) _ _ ((path (hx i)).trans (hx j))
  · rintro ⟨⟨x⟩,h⟩
    exact ⟨x,fun y => ReflTransGen.mono (fun u v => (e u v).mpr) _ _ (h x y)⟩

def keep (G : Net V A) (e a : A) := a ∉ orbitE G e
abbrev Rem (G : Net V A) (e : A) := {a : A // a ≠ e ∧ a ≠ G.rev e}

theorem retained {G : Net V A} {e a : A} : keep G e a ↔ a ≠ e ∧ a ≠ G.rev e := by
  simp [keep,orbitE]

theorem linked_iff (G : Net V A) (e : A) (u v : V) :
    linked G (keep G e) u v ↔ ∃ es, (awayFromArc (paired G) e).isWalk u es v := by
  constructor
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ⟨[],rfl⟩
    | head he _ ih =>
      obtain ⟨a,ha,rfl,rfl⟩ := he
      obtain ⟨es,hes⟩ := ih
      exact ⟨(⟨a,retained.mp ha⟩ : Rem G e)::es,rfl,hes⟩
  · rintro ⟨es,h⟩
    induction es generalizing u with
    | nil =>
      change u = v at h
      subst u;exact .refl
    | cons a es ih =>
      obtain ⟨rfl,hw⟩ := h
      exact .head ⟨a.val,retained.mpr a.property,rfl,rfl⟩ (ih _ hw)

theorem read_path (G : Net V A) (e : A) (w : Rem G e) (p : List (Rem G e)) (v : V)
    (hw : (awayFromArc (paired G) e).isWalk (G.tail w.val) (w::p) v)
    (hr : reduced (paired G) ((w::p).map Subtype.val)) :
    ∃ b, ReflTransGen (around G (keep G e)) w.val b ∧ head G b = v := by
  induction p generalizing w with
  | nil => exact ⟨w.val,.refl,hw.2⟩
  | cons a p ih =>
    obtain ⟨hn,hc⟩ := List.isChain_cons_cons.mp hr
    obtain ⟨b,hb,he⟩ := ih a ⟨rfl,hw.2.2⟩ hc
    exact ⟨b,.head ⟨retained.mpr w.property,retained.mpr a.property,hn⟩ hb,he⟩

theorem build_path (G : Net V A) (e a b : A) (ha : keep G e a)
    (h : ReflTransGen (around G (keep G e)) a b) :
    ∃ p : List (Rem G e),
      (awayFromArc (paired G) e).isWalk (G.tail a) (⟨a,retained.mp ha⟩::p) (head G b) ∧
      reduced (paired G) (a::p.map Subtype.val) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[],⟨rfl,rfl⟩,List.isChain_singleton _⟩
  | @head a c hc _ ih =>
    obtain ⟨p,hp,hr⟩ := ih hc.2.1
    let t : Rem G e := ⟨c,retained.mp hc.2.1⟩
    refine ⟨t::p,⟨rfl,?_⟩,List.IsChain.cons_cons hc.2.2 hr⟩
    change (awayFromArc (paired G) e).isWalk (head G a) (t::p) (head G b)
    rw [hc.2.2.1]
    exact hp

theorem loopy_eq (G : Net V A) : Audit.A4292.Friedman0405020LateReadback.oneLoopy (paired G) ↔
    oneLoopy G := by
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨(connected_eq G).mp hc,fun e v => ?_⟩
    obtain ⟨u,p,w,hp,hw,he,hr⟩ := h e v
    cases w with
    | nil => exact (hw rfl).elim
    | cons a w =>
      have hu : u = G.tail a.val := he.1
      subst u
      exact ⟨a.val,(linked_iff G e _ _).mpr ⟨p,hp⟩,retained.mpr a.property,read_path G e a w _ he hr⟩
  · rintro ⟨hc,h⟩
    refine ⟨(connected_eq G).mpr hc,fun e v => ?_⟩
    obtain ⟨a,hp,ha,b,hb,he⟩ := h e v
    obtain ⟨p,hw⟩ := (linked_iff G e _ _).mp hp
    obtain ⟨q,hq,hr⟩ := build_path G e a b ha hb
    rw [he] at hq
    exact ⟨_,p,_,hw,List.cons_ne_nil _ _,hq,hr⟩

def route (G : Net V A) := (graphAsVLG (paired G)).isWalk

theorem inventory (G : Net V A) (x y : V) (p : List A) (h : route G x p y) :
    (x :: p.map (head G)).Perm (y :: p.map G.tail) := by
  induction p generalizing x with
  | nil =>
    change x = y at h
    subst x
    exact List.Perm.refl _
  | cons a p ih =>
    have e : x = G.tail a := h.1
    subst x
    exact ((ih (head G a) h.2).cons (G.tail a)).trans (List.Perm.swap _ _ _)

theorem vertex_arcs (G : Net V A) {u v : V} {p : List A} (hc : cycleWalk (paired G) u p)
    (hv : v ∈ p.map G.tail) :
    ∃ a b, a ∈ p ∧ G.rev b ∈ p ∧ G.tail a = v ∧ G.tail b = v ∧
    ∀ c, G.tail c = v → (c ∈ p ∨ G.rev c ∈ p) → c = a ∨ c = b := by
  have he := (inventory G u u p hc.2.1).cons_inv
  have hd : (p.map G.tail).Nodup := hc.2.2.2
  obtain ⟨a,ha,ea⟩ := List.mem_map.mp hv
  obtain ⟨z,hz,ez⟩ := List.mem_map.mp (he.mem_iff.mpr hv)
  refine ⟨a,G.rev z,ha,by rw [G.back]; exact hz,ea,ez,?_⟩
  intro c e h
  rcases h with hj|hj
  · exact .inl (List.inj_on_of_nodup_map hd hj ha (e.trans ea.symm))
  · have eq : head G (G.rev c) = head G z := by
      rw [ez,head,G.back,e]
    have h1 := List.inj_on_of_nodup_map (he.nodup_iff.mpr hd) hj hz eq
    rw [←h1,G.back]
    exact .inr rfl

theorem two_force {G : Net V A} (h : two G) (v : V) (a b : A)
    (f : ∀ c, G.tail c = v → c = a ∨ c = b) : a ≠ b := by
  obtain ⟨x,y,n,hx,hy⟩ := h v
  rintro rfl
  exact n ((or_self_iff.mp (f x hx)).trans (or_self_iff.mp (f y hy)).symm)

theorem cover_ring (G : Net V A) (h : connectedN G) (ht : two G)
    (hc : coversCycle (paired G)) : isRing G := by
  obtain ⟨u,p,hp,hall,hcover⟩ := hc
  have finite : Finite V := by
    apply Set.finite_univ_iff.mp
    exact (p.map G.tail).finite_toSet.subset (fun v _ => hall v)
  refine ⟨h,finite,?_,?_⟩
  · intro c he
    have hm : c ∈ p := (hcover c).elim id (by change G.rev c ∈ p → _;rw [he];exact id)
    obtain ⟨a,b,ha,hb,ea,eb,z⟩ := vertex_arcs G hp (show G.tail c ∈ p.map G.tail from hall _)
    have hn := two_force ht _ a b fun d e => z d e (hcover _)
    have hd : (p.map G.tail).Nodup := hp.2.2.2
    have hq := (inventory G u u p hp.2.1).cons_inv.nodup_iff.mpr hd
    have ac := List.inj_on_of_nodup_map hd ha hm ea
    have bc : G.rev b = c := List.inj_on_of_nodup_map hq hb hm (by rw [head,G.back,eb,head,he])
    exact hn (by rw [ac,←he,←bc,G.back])
  · intro v
    obtain ⟨a,b,ha,hb,ea,eb,z⟩ := vertex_arcs G hp (show v ∈ p.map G.tail from hall _)
    have f (c) (e : G.tail c = v) : c = a ∨ c = b := z c e (hcover _)
    refine ⟨a,b,two_force ht _ _ _ f,fun c => ⟨f c,?_⟩⟩
    rintro (rfl|rfl) <;> assumption

theorem stop_before (G : Net V A) (u v x : V) (p : List A) (hw : route G u p v)
    (hx : x ∈ p.map G.tail ∨ x = v) :
    ∃ q r, p = q ++ r ∧ route G u q x ∧ x ∉ q.map G.tail := by
  induction p generalizing u with
  | nil =>
    have e : u = v := hw
    have h : x = v := hx.resolve_left (List.not_mem_nil)
    exact ⟨[],[],rfl,e.trans h.symm,List.not_mem_nil⟩
  | cons a p ih =>
    have hu : u = G.tail a := hw.1
    by_cases e : x = G.tail a
    · exact ⟨[],a::p,rfl,hu.trans e.symm,List.not_mem_nil⟩
    · obtain ⟨q,r,hq,h1,h2⟩ := ih (head G a) hw.2 (by simpa [e] using hx)
      exact ⟨a::q,r,by rw [hq];rfl,⟨hu,h1⟩,by simp [e,h2]⟩

theorem simple_repeat (G : Net V A) (v : V) (a : A) (p : List A)
    (hw : route G (head G a) p v) (hr : reduced (paired G) (a::p))
    (hd : (p.map G.tail).Nodup) (hx : G.tail a ∈ p.map G.tail ∨ G.tail a = v) :
    ∃ w q, cycleWalk (paired G) w q := by
  obtain ⟨q,r,rfl,hq,hx⟩ := stop_before G _ _ _ _ hw hx
  have h1 : reduced (paired G) (a::q) := (List.isChain_append.mp
    (show reduced (paired G) ((a::q)++r) from hr)).1
  have h2 : (q.map G.tail).Nodup := by
    rw [List.map_append] at hd
    exact (List.nodup_append.mp hd).1
  exact ⟨G.tail a,a::q,List.cons_ne_nil _ _,⟨rfl,hq⟩,h1,List.nodup_cons.mpr ⟨hx,h2⟩⟩

theorem before_arc (G : Net V A) (ht : two G) (u v : V) (p : List A)
    (hw : route G u p v) (hr : reduced (paired G) p) :
    ∃ a, head G a = u ∧ reduced (paired G) (a::p) := by
  obtain ⟨a,b,hn,ha,hb⟩ := ht u
  cases p with
  | nil => exact ⟨G.rev a,by rw [head,G.back,ha],List.isChain_singleton _⟩
  | cons c q =>
    obtain ⟨t,h,e⟩ : ∃ t, G.tail t = u ∧ t ≠ c := by
      by_cases ne : a = c
      · exact ⟨b,hb,ne ▸ hn.symm⟩
      · exact ⟨a,ha,ne⟩
    have f : head G (G.rev t) = u := by rw [head,G.back,h]
    have g : G.rev (G.rev t) ≠ c := by rw [G.back];exact e
    exact ⟨G.rev t,f,List.IsChain.cons_cons ⟨f.trans hw.1,g⟩ hr⟩

theorem cycle_exists (G : Net V A) (h : connectedN G) (ht : two G) [Finite V] :
    ∃ u p, cycleWalk (paired G) u p := by
  classical
  let _ := Fintype.ofFinite V
  by_contra hn
  have paths (n : ℕ) : ∃ u v p, route G u p v ∧ reduced (paired G) p ∧
      (p.map G.tail).Nodup ∧ p.length = n := by
    induction n with
    | zero =>
      obtain ⟨u⟩ := h.1
      exact ⟨u,u,[],rfl,List.isChain_nil,List.nodup_nil,rfl⟩
    | succ n ih =>
      obtain ⟨u,v,p,hw,hr,hd,hl⟩ := ih
      obtain ⟨a,rfl,hc⟩ := before_arc G ht u v p hw hr
      have e : G.tail a ∉ p.map G.tail := fun ha =>
        hn (simple_repeat _ _ _ _ hw hc hd (.inl ha))
      exact ⟨_,_,a::p,⟨rfl,hw⟩,hc,List.nodup_cons.mpr ⟨e,hd⟩,by simp [hl]⟩
  obtain ⟨_,_,p,_,_,hd,hl⟩ := paths (Fintype.card V+1)
  have := hd.length_le_card
  simp [hl] at this

theorem no_opposites (G : Net V A) (h : ∀ a, G.rev a ≠ a) (u v : V) (p : List A)
    (hw : route G u p v) (hr : reduced (paired G) p) (hd : (p.map G.tail).Nodup) :
    ∀ a ∈ p, G.rev a ∉ p := by
  induction p generalizing u with
  | nil => simp
  | cons b p ih =>
    have nd : (p.map G.tail).Nodup := (List.nodup_cons.mp hd).2
    have aux : G.rev b ∉ p := by
      cases p with
      | nil => exact List.not_mem_nil
      | cons c p =>
        intro hm
        have e : G.tail (G.rev b) = G.tail c := hw.2.1
        have n : G.rev b ≠ c := (List.isChain_cons_cons.mp hr).1.2
        exact n (List.inj_on_of_nodup_map nd hm (List.mem_cons_self) e)
    intro a ha he
    rcases List.mem_cons.mp ha with rfl|ha
    · exact aux ((List.mem_cons.mp he).resolve_left (h _))
    rcases List.mem_cons.mp he with e|he
    · exact aux (by rw [←e,G.back];exact ha)
    · exact ih (head G b) hw.2 hr.tail nd a ha he

def InCycle (G : Net V A) (p : List A) (a : A) := a ∈ p ∨ G.rev a ∈ p

theorem two_only {G : Net V A} (h : isRing G) {a b c : A} {v : V}
    (ha : G.tail a = v) (hb : G.tail b = v) (hn : a ≠ b) (hc : G.tail c = v) :
    c = a ∨ c = b := by
  obtain ⟨x,y,_,e⟩ := h.2.2.2 v
  rcases (e a).mp ha with h1|h1 <;> rcases (e b).mp hb with h2|h2 <;>
    rcases (e c).mp hc with h3|h3 <;> grind

theorem ring_cover (G : Net V A) (h : isRing G) (ht : two G) : coversCycle (paired G) := by
  have hf := h.2.1
  obtain ⟨u,p,hp⟩ := cycle_exists G h.1 ht
  have forced {v : V} (hv : v ∈ p.map G.tail) (a : A) (ha : G.tail a = v) : InCycle G p a := by
    obtain ⟨b,c,hb,hc,eb,ec,_⟩ := vertex_arcs G hp hv
    have ne : b ≠ c := by
      rintro rfl
      exact no_opposites G h.2.2.1 u u p hp.2.1 hp.2.2.1 hp.2.2.2 _ hb hc
    rcases two_only h eb ec ne ha with rfl|rfl
    · exact .inl hb
    · exact .inr hc
  have start : u ∈ p.map G.tail := by
    cases p with
    | nil => exact (hp.1 rfl).elim
    | cons a p => exact List.mem_cons.mpr (.inl hp.2.1.1)
  have all (v : V) : v ∈ p.map G.tail := by
    have hpath := h.1.2 u v
    induction hpath with
    | refl => exact start
    | tail _ he ih =>
      obtain ⟨a,_,ha,hb⟩ := he
      rcases forced ih a ha with h1|h1
      · exact (inventory G u u p hp.2.1).cons_inv.mem_iff.mp (List.mem_map.mpr ⟨a,h1,hb⟩)
      · exact List.mem_map.mpr ⟨_,h1,hb⟩
  exact ⟨u,p,hp,all,fun a => forced (all _) a rfl⟩

theorem criterion (G : Net V A) (hc : connectedN G) :
    (¬ coversCycle (paired G) ∧ degreeAtLeastTwo (paired G)) ↔ (¬isRing G ∧ two G) :=
  ⟨fun a => ⟨fun r => a.1 (ring_cover G r a.2),a.2⟩,
   fun a => ⟨fun r => a.1 (cover_ring G hc a.2 r),a.2⟩⟩

theorem counted (h : Audit.A4292.claim_22) [Countable V] [Countable A]
    (G : Net V A) (hc : connectedN G) : statement G := by
  obtain ⟨u,v,_⟩ := h _ _ (paired G) ((connected_eq G).mpr hc)
  exact ⟨(loopy_eq G).symm.trans u,u.symm.trans (v.trans (criterion G hc))⟩

theorem regular_good (G : Net V A) (d : ℕ) (hd : 3 ≤ d)
    (h : ∀ v, Finite {e // G.tail e = v} ∧ Nat.card {e // G.tail e = v} = d)
    (hc : connectedN G) : ¬isRing G ∧ two G := by
  have not_two (v : V) (f : Bool → {e // G.tail e = v}) (hf : Function.Surjective f) : False := by
    have k := Nat.card_le_card_of_surjective _ hf
    rw [(h v).2] at k
    simp at k
    omega
  constructor
  · intro r
    obtain ⟨v⟩ := hc.1
    obtain ⟨a,b,_,e⟩ := r.2.2.2 v
    let x : {e // G.tail e = v} := ⟨a,(e a).mpr (.inl rfl)⟩
    let y : {e // G.tail e = v} := ⟨b,(e b).mpr (.inr rfl)⟩
    apply not_two v (fun i => if i then x else y)
    intro z
    rcases (e _).mp z.property with h1|h1
    · exact ⟨true,Subtype.ext h1.symm⟩
    · exact ⟨false,Subtype.ext h1.symm⟩
  · intro v
    have hf := (h v).1
    have hn : Nontrivial {e // G.tail e = v} := by
      let _ := Fintype.ofFinite {e // G.tail e = v}
      rw [←Fintype.one_lt_card_iff_nontrivial,←Nat.card_eq_fintype_card,(h v).2]
      omega
    obtain ⟨a,b,hne⟩ := exists_pair_ne {e // G.tail e = v}
    exact ⟨a.val,b.val,fun e => hne (Subtype.ext e),a.property,b.property⟩

theorem to_paired (h : Audit.A4292s22.claim_1) : Audit.A4292.claim_22 := by
  intro V A _ _ F hF
  let G := network F
  have hc := (connected_eq G).mp hF
  obtain ⟨u,w⟩ := h _ _ G hc
  refine ⟨(loopy_eq G).trans u,((loopy_eq G).trans u).trans (w.trans (criterion G hc).symm),?_⟩
  intro d hd hr
  exact w.mpr (regular_good G d hd hr hc)

theorem source_all (G : Net V A) (hc : connectedN G) [Nonempty A] :
    Function.Surjective G.tail := by
  obtain ⟨a⟩ := ‹Nonempty A›
  intro v
  have h := hc.2 (G.tail a) v
  cases h with
  | refl => exact ⟨a,rfl⟩
  | tail _ he =>
    obtain ⟨b,_,_,hb⟩ := he
    exact ⟨G.rev b,hb⟩

theorem ring_finite (G : Net V A) (h : isRing G) : Finite A := by
  have hf := h.2.1
  choose a b hn e using h.2.2.2
  apply Finite.of_surjective (fun p : V × Bool => if p.2 then a p.1 else b p.1)
  intro z
  rcases (e (G.tail z) z).mp rfl with h1|h1
  · exact ⟨(G.tail z,true),h1.symm⟩
  · exact ⟨(G.tail z,false),h1.symm⟩

open Set

def Supported (P : Set A → Prop) :=
  ∃ s : Set A, s.Countable ∧ ∀ t, s ⊆ t → P t

theorem support_pair {P Q : Set A → Prop} (hp : Supported P) (hq : Supported Q) :
    Supported fun t => P t ∧ Q t := by
  obtain ⟨s,hs,u⟩ := hp
  obtain ⟨r,hr,v⟩ := hq
  exact ⟨s ∪ r,hs.union hr,fun t ht =>
    ⟨u t (subset_union_left.trans ht),v t (subset_union_right.trans ht)⟩⟩

theorem support_arrow {P : Set A → Prop} {F : Prop} (h : F → Supported P) :
    Supported fun t => F → P t := by
  by_cases f : F
  · obtain ⟨s,hs,e⟩ := h f
    exact ⟨s,hs,fun t ht _ => e t ht⟩
  · exact ⟨∅,countable_empty,fun _ _ x => (f x).elim⟩

def stepIn (T : Set A) (R : A → A → Prop) (a b : A) := a ∈ T ∧ b ∈ T ∧ R a b

theorem support_path (R : A → A → Prop) (a b : A) (h : ReflTransGen R a b) :
    Supported (fun t => ReflTransGen (stepIn t R) a b) := by
  induction h with
  | refl => exact ⟨∅,countable_empty,fun _ _ => .refl⟩
  | @tail b c _ hu ih =>
    obtain ⟨s,hs,p⟩ := ih
    refine ⟨insert b (insert c s),(hs.insert c).insert b,fun t ht => ?_⟩
    exact (p t (fun i hi => ht (by simp [hi]))).tail
      ⟨ht (by simp),ht (by simp),hu⟩

theorem support_link (G : Net V A) (P : A → Prop) (u v : V) (h : linked G P u v) :
    Supported (fun t => linked G (fun a => a ∈ t ∧ P a) u v) := by
  induction h with
  | refl => exact ⟨∅,countable_empty,fun _ _ => .refl⟩
  | tail _ he ih =>
    obtain ⟨s,hs,p⟩ := ih
    obtain ⟨a,ha,hu,hv⟩ := he
    refine ⟨insert a s,hs.insert a,fun t ht => ?_⟩
    exact (p t ((subset_insert _ _).trans ht)).tail
      ⟨a,⟨ht (by simp),ha⟩,hu,hv⟩

def internalLoop (G : Net V A) (e y : A) (T : Set A) :=
  ∃ a ∈ T, ∃ b ∈ T, linked G (fun x => x ∈ T ∧ keep G e x) (G.tail y) (G.tail a) ∧
    keep G e a ∧ ReflTransGen (stepIn T (around G (keep G e))) a b ∧ head G b = G.tail a

def twoAt (G : Net V A) (e : A) (T : Set A) :=
  ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ G.tail a = G.tail e ∧ G.tail b = G.tail e

def requirements (G : Net V A) (x y : A) (T : Set A) :=
  G.rev x ∈ T ∧
  linked G (fun a => a ∈ T ∧ True) (G.tail x) (G.tail y) ∧
  (reaches G → ReflTransGen (stepIn T (nextArc G)) x y) ∧
  (two G → twoAt G x T) ∧
  (oneLoopy G → internalLoop G x y T)

theorem witnessed (G : Net V A) (hc : connectedN G) (x y : A) :
    Supported (requirements G x y) := by
  unfold requirements
  apply support_pair
  · exact ⟨{G.rev x},countable_singleton _,fun _ ht => ht (mem_singleton _)⟩
  apply support_pair (support_link G (fun _ => True) _ _ (hc.2 _ _))
  apply support_pair (support_arrow (fun hr : reaches G => support_path _ _ _ (hr x y)))
  apply support_pair
  · apply support_arrow
    intro ht
    obtain ⟨a,b,hn,ha,hb⟩ := ht (G.tail x)
    exact ⟨{a,b},(countable_singleton _).insert _,fun _ e =>
      ⟨a,e (by simp),b,e (by simp),hn,ha,hb⟩⟩
  · apply support_arrow
    intro h
    obtain ⟨a,hl,ha,b,hr,hb⟩ := h.2 x (G.tail y)
    obtain ⟨s,hs,sub⟩ := support_pair (support_link G (keep G x) _ _ hl)
      (support_path (around G (keep G x)) _ _ hr)
    refine ⟨insert a (insert b s),(hs.insert _).insert _,fun t e => ?_⟩
    obtain ⟨p,q⟩ := sub t (fun i hi => e (by simp [hi]))
    exact ⟨a,e (by simp),b,e (by simp),p,ha,q,hb⟩

theorem exhaust (G : Net V A) (hc : connectedN G) [Infinite A] (a b : A) :
    ∃ T : Set A, T.Countable ∧ Infinite T ∧ a ∈ T ∧ b ∈ T ∧
      ∀ x ∈ T, ∀ y ∈ T, requirements G x y T := by
  choose W hw hs using (show ∀ x y, ∃ s : Set A, s.Countable ∧
    ∀ t, s ⊆ t → requirements G x y t from witnessed G hc)
  let emb := Infinite.natEmbedding A
  let step := fun s : Set A => s ∪ ⋃ x ∈ s, ⋃ y ∈ s, W x y
  let S : ℕ → Set A := Nat.rec (insert a (insert b (Set.range emb))) (fun _ t => step t)
  have inc : Monotone S := monotone_nat_of_le_succ (fun _ => subset_union_left)
  have small (n) : (S n).Countable := by
    induction n with
    | zero => exact ((countable_range emb).insert b).insert a
    | succ n ih =>
      exact ih.union (ih.biUnion fun x _ => ih.biUnion fun y _ => hw x y)
  let T := ⋃ n, S n
  have sub (i) : S i ⊆ T := subset_iUnion S i
  have inj : Function.Injective (fun i : ℕ => (⟨emb i,sub 0 (by
      change emb i ∈ insert a (insert b (Set.range emb))
      simp)⟩ : T)) := by
    intro i j e
    exact emb.injective (congrArg Subtype.val e)
  refine ⟨T,countable_iUnion small,Infinite.of_injective _ inj,
    sub 0 (mem_insert _ _),sub 0 (mem_insert_of_mem _ (mem_insert _ _)),?_⟩
  intro x hx y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  let m := max i j
  have xm : x ∈ S m := inc (le_max_left _ _) hi
  have ym : y ∈ S m := inc (le_max_right _ _) hj
  apply hs x y T
  intro z hz
  apply sub (m+1)
  exact Or.inr (mem_iUnion₂.mpr ⟨x,xm,mem_iUnion₂.mpr ⟨y,ym,hz⟩⟩)

variable {G : Net V A} {T : Set A}

def ClosedNet (G : Net V A) (T : Set A) := ∀ x ∈ T, ∀ y ∈ T, requirements G x y T

def subNet (G : Net V A) (T : Set A) (c : ClosedNet G T) : Net (G.tail '' T) T where
  tail e := ⟨G.tail e.val,e.val,e.property,rfl⟩
  rev e := ⟨G.rev e.val,(c e.val e.property _ e.property).1⟩
  back e := Subtype.ext (G.back e.val)

theorem next_sub (c : ClosedNet G T) (a b : T) :
    nextArc (subNet G T c) a b ↔ nextArc G a.val b.val := by
  unfold nextArc
  rw [Subtype.ext_iff,Ne,Subtype.ext_iff]
  rfl

theorem keep_sub (c : ClosedNet G T) (e a : T) :
    keep (subNet G T c) e a ↔ keep G e.val a.val := by
  rw [retained,retained]
  simp only [Ne,Subtype.ext_iff]
  rfl

theorem pull_path {R : A → A → Prop} {r : T → T → Prop}
    (step : ∀ a b : T, R a.val b.val → r a b) (a b : T)
    (h : ReflTransGen (stepIn T R) a.val b.val) : ReflTransGen r a b := by
  obtain ⟨a,ha⟩ := a
  obtain ⟨b,hb⟩ := b
  change ReflTransGen (stepIn T R) a b at h
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact (ih he.1).tail (step _ _ he.2.2)

theorem pull_link (c : ClosedNet G T) {P : A → Prop} {Q : T → Prop}
    (valid : ∀ a : T, P a.val → Q a) (u v : G.tail '' T)
    (h : linked G (fun a => a ∈ T ∧ P a) u.val v.val) :
    linked (subNet G T c) Q u v := by
  obtain ⟨u,hu⟩ := u
  obtain ⟨v,hv⟩ := v
  change linked G _ u v at h
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨a,⟨ha,hp⟩,rfl,rfl⟩ := he
    exact (ih ⟨a,ha,rfl⟩).tail ⟨⟨a,ha⟩,valid _ hp,rfl,rfl⟩

theorem sub_connected (c : ClosedNet G T) (x : T) : connectedN (subNet G T c) := by
  refine ⟨⟨(subNet G T c).tail x⟩,?_⟩
  rintro ⟨_,a,ha,rfl⟩ ⟨_,b,hb,rfl⟩
  exact pull_link c (P:=fun _ => True) (fun _ _ => trivial) _ _ (c a ha b hb).2.1

theorem sub_reaches (c : ClosedNet G T) (h : reaches G) : reaches (subNet G T c) :=
  fun a b => pull_path (fun x y => (next_sub c x y).mpr) a b
    ((c _ a.property _ b.property).2.2.1 h)

theorem sub_two (c : ClosedNet G T) (h : two G) : two (subNet G T c) := by
  rintro ⟨_,a,ha,rfl⟩
  obtain ⟨x,hx,y,hy,ne,ex,ey⟩ := (c a ha a ha).2.2.2.1 h
  exact ⟨⟨x,hx⟩,⟨y,hy⟩,fun e => ne (congrArg Subtype.val e),Subtype.ext ex,Subtype.ext ey⟩

theorem sub_loopy (c : ClosedNet G T) (h : oneLoopy G) (x : T) :
    oneLoopy (subNet G T c) := by
  refine ⟨sub_connected c x,?_⟩
  rintro e ⟨_,y,hy,rfl⟩
  obtain ⟨a,ha,b,hb,p,k,r,hb'⟩ := (c _ e.property y hy).2.2.2.2 h
  let i : T := ⟨a,ha⟩
  let j : T := ⟨b,hb⟩
  refine ⟨i,pull_link c (P:=keep G e.val) (fun a => (keep_sub c e a).mpr) _ _ p,
    (keep_sub c e i).mpr k,j,?_,Subtype.ext hb'⟩
  exact pull_path (R:=around G (keep G e.val)) (fun u v huv =>
    ⟨(keep_sub c _ _).mpr huv.1,(keep_sub c _ _).mpr huv.2.1,(next_sub c _ _).mpr huv.2.2⟩) i j r

theorem lift_reach (c : ClosedNet G T) (h : reaches (subNet G T c)) (a b : T) :
    ReflTransGen (nextArc G) a.val b.val :=
  ReflTransGen.lift (r:=nextArc (subNet G T c)) (p:=nextArc G) Subtype.val
    (fun x y => (next_sub c x y).mp) a b (h a b)

theorem lift_loop (c : ClosedNet G T) (h : oneLoopy (subNet G T c)) (e : T) (v : G.tail '' T) :
    ∃ a, linked G (keep G e.val) v.val (G.tail a) ∧ onReducedReturn G (keep G e.val) a := by
  obtain ⟨u,hp,hu,b,hr,hb⟩ := h.2 e v
  refine ⟨u.val,?_,(keep_sub c _ _).mp hu,b.val,?_,congrArg Subtype.val hb⟩
  · unfold linked at hp ⊢
    refine ReflTransGen.lift (fun x : (G.tail '' T) => x.val) ?_ _ _ hp
    rintro x y ⟨a,ha,hx,hy⟩
    exact ⟨a.val,(keep_sub c _ _).mp ha,congrArg Subtype.val hx,congrArg Subtype.val hy⟩
  · refine ReflTransGen.lift (fun a : T => a.val) ?_ _ _ hr
    intro x y xy
    exact ⟨(keep_sub c _ _).mp xy.1,(keep_sub c _ _).mp xy.2.1,(next_sub c _ _).mp xy.2.2⟩

theorem facet (h : Audit.A4292.claim_22) (hc : connectedN G) [Infinite A] (a b : A) :
    ∃ (T : Set A) (c : ClosedNet G T), a ∈ T ∧ b ∈ T ∧ Infinite T ∧ statement (subNet G T c) := by
  obtain ⟨T,ht,hi,ha,hb,c⟩ := exhaust G hc a b
  have ca := ht.to_subtype
  have cv := (ht.image G.tail).to_subtype
  exact ⟨T,c,ha,hb,hi,counted h (subNet G T c) (sub_connected c ⟨a,ha⟩)⟩

theorem unbounded (h : Audit.A4292.claim_22) (hc : connectedN G) [Infinite A] :
    statement G := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro hl a b
    obtain ⟨T,c,ha,hb,_,st⟩ := facet h hc a b
    have hs := st.1.mp (sub_loopy c hl ⟨a,ha⟩)
    exact lift_reach c hs ⟨a,ha⟩ ⟨b,hb⟩
  · intro hr
    refine ⟨hc,?_⟩
    intro e v
    obtain ⟨a,rfl⟩ := source_all G hc v
    obtain ⟨T,c,he,ha,_,st⟩ := facet h hc e a
    exact lift_loop c (st.1.mpr (sub_reaches c hr)) ⟨e,he⟩ ⟨_,a,ha,rfl⟩
  · intro hr
    refine ⟨fun r => (not_finite_iff_infinite.mpr inferInstance) (ring_finite G r),?_⟩
    intro v
    obtain ⟨a,rfl⟩ := source_all G hc v
    obtain ⟨T,c,ha,_,_,st⟩ := facet h hc a a
    obtain ⟨x,y,ne,hx,hy⟩ := (st.2.mp (sub_reaches c hr)).2 ⟨_,a,ha,rfl⟩
    exact ⟨x.val,y.val,fun e => ne (Subtype.ext e),congrArg Subtype.val hx,congrArg Subtype.val hy⟩
  · rintro ⟨_,hd⟩ a b
    obtain ⟨T,c,ha,hb,hi,st⟩ := facet h hc a b
    have hs := st.2.mpr ⟨fun r => (not_finite_iff_infinite.mpr hi) (ring_finite _ r),sub_two c hd⟩
    exact lift_reach c hs ⟨a,ha⟩ ⟨b,hb⟩

theorem solution : Audit.A4292.claim_22 ↔ Audit.A4292s22.claim_1 := by
  refine ⟨?_,to_paired⟩
  intro h V A G hc
  cases finite_or_infinite A with
  | inr hi => exact unbounded h hc
  | inl hf =>
    have cv : Countable V := by
      cases isEmpty_or_nonempty A with
      | inr ha => exact Function.Surjective.countable (source_all G hc)
      | inl ha =>
        have tiny : Subsingleton V := by
          constructor
          intro i j
          have z := hc.2 i j
          cases z with
          | refl => rfl
          | tail _ he => exact (isEmptyElim he.choose)
        exact inferInstance
    exact counted h G hc

end Sub.S4487
